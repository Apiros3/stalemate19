"""Generate or verify the source distribution manifest, including the proof inputs."""

import argparse
from build import ROOT, digest


def distribution():
    roots = [
        ".gitattributes",
        ".gitignore",
        "README.md",
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "verify",
        "Stalemate.lean",
    ]
    patterns = [
        ".github/workflows/*.yml",
        "Stalemate/**/*.lean",
        "tools/*.py",
        "tools/*.lean",
        "data/*.txt",
        "docs/*.md",
        "evidence/**/*.lean",
        "evidence/**/*.log",
    ]
    paths = [ROOT / name for name in roots]
    for pattern in patterns:
        paths.extend(ROOT.glob(pattern))
    return sorted(paths, key=lambda path: path.relative_to(ROOT).as_posix())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh SHA256SUMS after editing")
    args = parser.parse_args()
    files = distribution()
    manifest = ROOT / "SHA256SUMS"
    content = "".join(f"{digest(p)}  {p.relative_to(ROOT).as_posix()}\n" for p in files)
    if args.write:
        manifest.write_text(content)
    elif manifest.read_text() != content:
        raise SystemExit("SHA256SUMS differs from the sources. Check with sha256sum -c SHA256SUMS.")
    print(f"{len(files)} distribution files")
