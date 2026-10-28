"""Compare unsigned tombstones with the original John document and exercise two-head order."""

import subprocess
import sys


VERSION = "bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq"
DOCID = "bae-03f1335f-0558-5c3d-8f5f-c688330cccc9"
BIRTH = "01711220931f3317c70e41a210ba121ac40d6a21a69f733e0f4bae3e365558bc6974d4b8"
TOMBSTONE = "01711220e0dbf3a5e1e2cc86b0712e3ad5cb70dd346a7fc0cda10f2e7203cabfd7c2345c"
EARLIER_TEXT = "017112209f7ef5f8bce12a42398938195a7e913d92326859fae58501b00c652ba9aac56b"


def main(executable):
    def delete(priority, *heads):
        run = subprocess.run([executable, VERSION, DOCID, str(priority), *heads],
                             capture_output=True, text=True, check=True)
        parent, identity = run.stdout.splitlines()
        role, frame, body = parent.split()
        assert role == "parent" and identity == "docid " + DOCID
        return frame, bytes.fromhex(body)

    frame, body = delete(1, BIRTH)
    assert frame == TOMBSTONE and len(body) == 166
    fork = delete(17, BIRTH, EARLIER_TEXT)
    assert fork == delete(17, EARLIER_TEXT, BIRTH)
    tag = bytes.fromhex("d82a582500")
    assert fork[1].endswith(b"\x65heads\x82" + tag + bytes.fromhex(EARLIER_TEXT)
                            + tag + bytes.fromhex(BIRTH))


if __name__ == "__main__":
    main(sys.argv[1])
