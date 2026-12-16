"""Match the tagged ZIP to the original hash and to the checked-out proof files."""
import hashlib
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
EXPECTED = "16e07a62fd74977f8d011714cbf25fe5d6bc5ed96c06ec86a371c751920b8279"


def main():
    path = Path(sys.argv[1])
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(block)
    listed = (ROOT / "Cube5-Lean-Solved.sha256").read_text().split()[0]
    if digest.hexdigest() != EXPECTED or listed != EXPECTED:
        raise SystemExit("Archive checksum mismatch")
    folder = ROOT / "proof"
    with zipfile.ZipFile(path) as z:
        names = z.namelist()
        actual = {x.relative_to(folder).as_posix() for x in folder.rglob("*") if x.is_file()}
        if len(names) != len(set(names)) or set(names) != actual:
            raise SystemExit("Unexpected release file set. Use a clean checkout.")
        for name in names:
            if z.read(name) != (folder / name).read_bytes():
                raise SystemExit(f"Archive mismatch in {name}")
    print(f"Matched {len(names)} files to the published archive. SHA-256 {EXPECTED}")


if __name__ == "__main__":
    main()
