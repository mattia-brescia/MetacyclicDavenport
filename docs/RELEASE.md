# How to publish

The repository is ready; nothing has been published. Each of these steps is for the author, or needs the author's
explicit authorization.

1. **Decide about the history.** The current files contain no local path and no name of a computer. The earlier commits
   do, in the records of `dati/`: the name of the user, of some folders and of the computer. Every commit also carries
   the e-mail address with which it was made (`git log --format=%ae | sort -u`). There are two ways:
   * *publish the whole history*. It shows how the work was done, and the commits which the reports cite can be found.
     The data above become public with it;
   * *publish only the present state*, as one commit of a new repository:
     `git archive --prefix=DavenportLean/ main | tar x -C DIRECTORY`, then `git init` there. The commits cited in
     `Audit/reports/`, `docs/REPORT.md` and `docs/AI.md` can then no longer be looked up, and the documents should say so.
2. **Look at `docs/MANDATE.md`**, the author's instructions, on which `docs/AI.md` relies: it would be public.
3. **Check** that nothing has come back: `git grep -nE '/Users/|/private/|\.local"' -- ':!docs/RELEASE.md'` must find
   nothing.
   (`archivio.py` writes the name of the computer in every new record.)
4. **Create the repository on GitHub and push** `main`. The workflow `.github/workflows/ci.yml` starts by itself. It has
   never been run: correct it if necessary before going on.
5. **Tag** the version, `git tag -a v1.0.0`, and push the tag. `CITATION.cff` has the number of the version; add
   `date-released`, `repository-code` and, if wanted, the ORCID of the author.
6. **Archive** the release with a DOI (Zenodo can do it from GitHub), and add the DOI to `CITATION.cff` and `README.md`.
7. **Blueprint**: `scripts/build_blueprint.sh` generates `blueprint/web/`, which can be put on GitHub Pages.
8. **Paper**: a later version on arXiv can refer to the repository and to its DOI.
