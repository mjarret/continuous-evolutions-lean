#!/usr/bin/env python3
"""Check the places in this library that the paper links to.

The paper links each of its numbered statements to a file and a line on the main branch. These
places are listed in `scripts/links.tsv` and never change, so the links of every version of the
paper stay correct. The check fails if

* the listed line no longer begins the comment above the listed declaration,
* a place that a tagged version of the library lists has left the list, or
* the statement index THEOREMS.md does not give the same place.

A declaration may be renamed, with its new name in the list. Its proof may change freely, since it
stands below the statement. If a proof needs another import, import it in a supporting file.

Usage: python3 scripts/check_links.py
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIST = "scripts/links.tsv"


def rows(text):
    return [tuple(line.split("\t")) for line in text.splitlines()[1:] if line]


def git(*args):
    run = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True)
    return run.stdout if run.returncode == 0 else ""


def declaration(lines, start):
    """The name declared below the comment that begins at this line, or None."""
    if start > len(lines) or not lines[start - 1].startswith("/--"):
        return None
    end = next((i for i in range(start - 1, len(lines)) if lines[i].rstrip().endswith("-/")), None)
    if end is None or end + 1 >= len(lines):
        return None
    found = re.match(r"(?:theorem|lemma|def|abbrev|structure) (\S+)", lines[end + 1])
    return found and found.group(1)


def main():
    problems = []
    listed = rows((ROOT / LIST).read_text())
    index = (ROOT / "THEOREMS.md").read_text()
    for name, file, line in listed:
        path = ROOT / file
        if not path.exists():
            problems.append(f"{file} is missing. It must stay, because the paper links to it.")
            continue
        lines = path.read_text().splitlines()
        if declaration(lines, int(line)) != name:
            now = [i for i in range(1, len(lines) + 1) if declaration(lines, i) == name]
            problems.append(f"{file}: {name} must begin at line {line}, and begins at {now}.")
        if f"| `{name}` | [{path.name}]({file}#L{line}) |" not in index:
            problems.append(f"THEOREMS.md does not give {file}#L{line} for {name}.")
    places = {(file, line) for _, file, line in listed}
    for tag in git("tag").split():
        for name, file, line in rows(git("show", f"{tag}:./{LIST}")):
            if (file, line) not in places:
                problems.append(f"{file}#L{line} ({name}) is listed in {tag} and must stay listed.")
    print(f"{len(listed)} places, {len(problems)} problems")
    for problem in problems:
        print("  " + problem)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
