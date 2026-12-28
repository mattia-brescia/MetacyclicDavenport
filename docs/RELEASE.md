# How to publish

The repository is ready; nothing has been published. Each of these steps is for the author, or needs the author's
explicit authorization.

1. **History**: decided. This repository has all the commits, without personal data; [HISTORY.md](HISTORY.md) says what
   was changed. New commits must be made with the same name and address: `git config user.name`, `git config user.email`.
2. **`docs/MANDATE.md`**, the author's instructions, on which `docs/AI.md` relies: read by the author, who
   agrees to its publication.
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
