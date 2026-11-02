"""Stage the public DefraDB Rust release used by the service benchmarks."""
from pathlib import Path
import subprocess
import tarfile
import tempfile
import urllib.request

RUST = "76e33a06a85d4e5108a59f2aac92070df70e51de"
URL = f"https://codeload.github.com/sourcenetwork/defradb.rs/tar.gz/{RUST}"


def application(cache, repo=None, archive=None):
    source = cache / "rust76"
    if source.is_dir():
        return source
    with tempfile.TemporaryDirectory(dir=cache) as temp:
        tree = Path(temp)
        if repo:
            archive = tree / "source.tar"
            subprocess.run(["git", "-C", repo, "archive", "--prefix=source/",
                            "--output", archive, RUST], check=True)
        elif archive is None:
            archive = tree / "source.tar.gz"
            urllib.request.urlretrieve(URL, archive)
        with tarfile.open(archive) as source_archive:
            if source_archive.pax_headers.get("comment") != RUST:
                raise ValueError(f"expected the upstream Git archive of {RUST}")
            source_archive.extractall(tree / "extract", filter="data")
        unpacked, = (tree / "extract").iterdir()
        unpacked.rename(source)
    return source

