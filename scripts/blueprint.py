#!/usr/bin/env -S python3 -I
"""Generate blueprint/src/content.tex from the source of the paper and from the dependency graph.

The blueprint is the text of the paper itself, in which every formalized statement carries the names of
its Lean declarations, its state and its dependencies. Nodes of the graph which are not labelled
environments of the paper (definitions given in the text, equations, external theorems) are stated in
an additional section at the end. Run scripts/graph.py first; then

    cd blueprint/src && ../../.tools/blueprint/bin/plastex -c plastex.cfg web.tex
"""
import json
import pathlib
import re
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
CLOSED = {"KERNEL VERIFIED", "SEMANTICALLY REVIEWED", "FULLY VERIFIED"}
ENVS = "theorem|lemma|proposition|corollary|definition"
paper = (ROOT / "sources/arXiv-2612.37532v1/Bass_multiwise.tex").read_text()
nodes = {n["label"]: n for n in tomllib.loads((ROOT / "Audit/graph.toml").read_text())["node"]}
state = json.loads((ROOT / "Audit/state.json").read_text())

inside = set(re.findall(r"\\begin\{(?:%s)\}(?:\[[^\n]*?\])?\\label\{([^}]*)\}" % ENVS, paper))


def tag(label):
    """Label used in the blueprint for a node of the graph."""
    return label if label in inside else "bp:" + label


def notes(label, proof):
    """The \\lean, \\leanok and \\uses commands for the statement or for the proof of a node."""
    n = nodes[label]
    closed = state[label]["state"] in CLOSED
    drafted = closed or state[label]["state"] not in {"NOT STARTED", "BLOCKED"}
    defs = [d for d in n["deps"] if nodes[d]["kind"] == "definition"]
    deps = [tag(d) for d in (n["deps"] if n["kind"] == "definition" else
                             [d for d in n["deps"] if d not in defs] if proof else defs)]
    out = "" if proof or not n["lean"] else "\\lean{" + ", ".join(n["lean"]) + "}"
    out += "\\leanok " if (closed if proof else drafted) else ""
    out += "\\uses{" + ", ".join(deps) + "}" if deps else ""
    return out


body = paper[paper.index("\\section{Introduction}"):paper.index("\\end{document}")]
body = re.sub(r"\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{[^{}]*\}", r"\1", body)
body = body.replace("\\subseq", "\\mathrel{\\mid}")
# The formula with a symbol instead of a number must not take a number.
body = re.sub(r"\\begin\{equation\}\\tag\{\$\\diamond\$\}\\label\{eq:bass\}(.*?)\\end\{equation\}",
              r"\\[\1\\tag{$\\diamond$}\\]", body, flags=re.S).replace("\\eqref{eq:bass}", "($\\diamond$)")

out, last, pos = [], None, 0
pattern = re.compile(r"\\begin\{(%s)\}(\[[^\n]*?\])?\\label\{([^}]*)\}|"
                     r"\\begin\{proof\}(\[[^\n]*?\\ref\{([^}]*)\}\])?" % ENVS)
for m in pattern.finditer(body):
    out.append(body[pos:m.end()])
    pos = m.end()
    if m.group(1):
        last = m.group(3)
        if last in nodes:
            out.append(notes(last, False) + "\n")
    else:
        target = m.group(5) or last
        if target in nodes:
            out.append("\\proves{" + target + "}" + notes(target, True) + "\n")
out.append(body[pos:])
text = "".join(out)

# The statements which the paper quotes without a proof: the graph needs a proof to show their state.
for label in sorted(inside & set(nodes)):
    if nodes[label]["kind"] == "definition" or f"\\proves{{{label}}}" in text:
        continue
    end = re.compile(r"\\end\{(?:%s)\}\n" % ENVS).search(text, text.index(f"\\label{{{label}}}")).end()
    note = nodes[label].get("source") or "The paper quotes this result; it is proved in the library"
    text = (text[:end] + f"\\begin{{proof}}\\proves{{{label}}}{notes(label, True)}\n{note}.\n\\end{{proof}}\n"
            + text[end:])

pre = ["\\section{Definitions, structural facts and external results}\n",
       "This section collects the nodes of the dependency graph which in the paper are not labelled ",
       "environments: definitions given in the text, displayed formulas and theorems quoted from the ",
       "literature. The preceding sections are the text of the paper, with the same numbers.\n"]
for label, n in nodes.items():
    if label in inside or n["role"] == "accessory" and "latex" not in n:
        continue
    env = "definition" if n["kind"] == "definition" else "theorem" if n["role"] == "external" else "lemma"
    if "latex" not in n:
        raise SystemExit(f"{label}: missing field 'latex' in Audit/graph.toml")
    pre.append(f"\n\\begin{{{env}}}[{n['title'].split(' G(m')[0]}]\\label{{bp:{label}}}"
               f"{notes(label, False)}\n{n['latex']}\n\\end{{{env}}}\n")
    if env != "definition":
        src = n.get("source")
        pre.append(f"\\begin{{proof}}{notes(label, True)}\n"
                   + (f"{src}." if src else "See the text of the paper.") + "\n\\end{proof}\n")
# The additional section goes last, so that the numbers are those of the paper.
(ROOT / "blueprint/src/content.tex").write_text(text + "\n" + "".join(pre))
print(f"{len(inside & set(nodes))} statements of the paper and "
      f"{sum(1 for x in nodes if x not in inside)} other nodes")
