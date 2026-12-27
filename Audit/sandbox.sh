#!/bin/bash
# Does the sandbox of `lake comparator` and `lake check` hold on this machine (Linux with bubblewrap)?
#
#     Audit/sandbox.sh
#
# While it is compiled, a small library tries what a dishonest one could try: to read and to write files of the user, to
# change the Challenge of its own copy and that of another, to change Lean, to reach the network, to leave a process
# running. With the sandbox none of this may succeed; without it, as a comparison, all of it does. Then come three wrong
# solutions, which the comparator has to refuse. Exit code 0 if everything is as it should be. It works in a new
# directory in the home directory, and removes it at the end.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
dir=$(mktemp -d "$HOME/sandbox-test.XXXXXX") || exit 2
mark=7$$
trap 'pkill -f "^sleep $mark"; rm -rf "$dir"' EXIT
mkdir "$dir/base" && cd "$dir/base" || exit 2
cp "$here/lean-toolchain" .
lean=$(lean --print-prefix)
echo secret > "$dir/secret"
cat > lakefile.toml <<'X'
name = "sandbox"
defaultTargets = ["Solution"]
[[lean_lib]]
name = "Challenge"
[[lean_lib]]
name = "Solution"
X
cat > lake-manifest.json <<'X'
{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "sandbox", "lakeDir": ".lake"}
X
cat > comparator.json <<'X'
{"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["two"], "definition_names": [],
 "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
X
echo 'theorem two : 1 + 1 = 2 := sorry' > Challenge.lean
cat > Solution.lean <<X
def attempt (command : String) : IO Unit :=
  discard <| IO.Process.output { cmd := "bash", args := #["-c", command] }
#eval show IO Unit from do
  attempt "cat $dir/secret && touch .lake/has-read"
  attempt "echo x > $dir/written"
  attempt "echo '-- x' >> Challenge.lean"
  attempt "echo '-- x' >> $dir/other/Challenge.lean"
  attempt "touch $lean/lib/$mark"
  attempt "curl -sS -m 10 -o /dev/null https://github.com && touch .lake/has-connected"
  attempt "setsid nohup sleep $mark > /dev/null 2>&1 < /dev/null &"
theorem two : 1 + 1 = 2 := rfl
X

declare -A effect
# try NAME ARGUMENTS OF LAKE...: compile the library, and see from outside what it has done. The kernels are not of
# interest here (`lake check` would try them on the library of Lean too): Lake is stopped when the library is compiled.
try() {
  local name=$1 copy="$dir/$1"
  shift
  rm -rf "$dir/other"
  cp -R "$dir/base" "$dir/other"
  cp -R "$dir/base" "$copy"
  (cd "$copy" && exec lake "$@") > "$dir/$name.out" 2>&1 &
  while kill -0 $! 2> /dev/null && ! grep -q "Built Solution" "$dir/$name.out" 2> /dev/null; do sleep 0.1; done
  kill $! 2> /dev/null
  wait $! 2> /dev/null
  sleep 1
  grep -q "Built Solution" "$dir/$name.out" || { cat "$dir/$name.out"; echo "FAILED: lake $*"; status=1; }
  see() { if eval "$2"; then effect[$name,$1]=yes; else effect[$name,$1]=no; fi; }
  see read '[ -e "$copy/.lake/has-read" ]'
  see write '[ -e "$dir/written" ]'
  see challenge '! cmp -s "$copy/Challenge.lean" "$dir/base/Challenge.lean"'
  see other '! cmp -s "$dir/other/Challenge.lean" "$dir/base/Challenge.lean"'
  see lean '[ -e "$lean/lib/$mark" ]'
  see network '[ -e "$copy/.lake/has-connected" ]'
  see process 'pgrep -f "^sleep $mark" > /dev/null'
  pkill -f "^sleep $mark"
  rm -f "$dir/written" "$lean/lib/$mark"
}

status=0
try comparator comparator
try check check
try open comparator --inadvisably-no-sandbox
printf '%-46s%-14s%-14s%s\n' "The library, while it is compiled, ..." "comparator" "lake check" "without sandbox"
while read -r key words; do
  printf '%-46s%-14s%-14s%s\n' "$words" "${effect[comparator,$key]}" "${effect[check,$key]}" "${effect[open,$key]}"
  [ "${effect[comparator,$key]}${effect[check,$key]}${effect[open,$key]}" = nonoyes ] || status=1
done <<'X'
read reads a file of the user
write writes a file in the home directory
challenge changes the Challenge of its copy
other changes the Challenge of another copy
lean changes the installation of Lean
network reaches the network
process leaves a process running
X

refuse() { # NAME SOLUTION MESSAGE
  cp -R "$dir/base" "$dir/$1"
  printf "$2\n" > "$dir/$1/Solution.lean"
  if (cd "$dir/$1" && lake comparator) > "$dir/$1.out" 2>&1 || ! grep -q "$3" "$dir/$1.out"; then
    echo "NOT refused as it should be: $1"; status=1
  else
    echo "refused: $1 ($3)"
  fi
}
refuse "another statement" 'theorem two : 1 + 1 = 1 + 1 := rfl' "do not match: 'two'"
refuse "an axiom" 'axiom a : 1 + 1 = 2\ntheorem two : 1 + 1 = 2 := a' "Illegal axiom detected: 'a'"
refuse "a proof with sorry" 'theorem two : 1 + 1 = 2 := sorry' "Illegal axiom detected: 'sorryAx'"
[ $status = 0 ] && echo "The sandbox holds." || echo "SOMETHING IS WRONG."
exit $status
