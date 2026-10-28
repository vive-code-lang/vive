"""Declare a two-field schema, create a document, patch it, delete it and reopen by ID."""
from pathlib import Path
import sys
import tempfile

from natural_wire import bind_schema, create, exchange, integer, patch


client = Path(sys.argv[1]).resolve()
version = 'bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq'
bind = bind_schema(version, (3, 'name'), (1, 'age'))
fields = [(0, b'\x03John'), (1, integer(27))]
ok = b'\0\0'
with tempfile.TemporaryDirectory() as directory:
    journal = Path(directory) / 'people'
    bound, created = exchange(client, journal, bind, create(*fields))
    assert bound == ok and created[:2] == ok
    doc_id, creation_root = created[2:42], created[42:]
    assert exchange(client, journal, patch(doc_id, (1, integer(-25)))) == [ok]
    committed = journal.read_bytes()
    get = bytes([1, 19, 1]) + doc_id
    piece = bytes([1, 21, 2])
    age, duplicate, first, rest = exchange(client, journal, get, create(*reversed(fields)),
                                            piece + b'\0\0' + doc_id, piece + b'\0\x80' + doc_id)
    assert age == ok + integer(-25) and duplicate == b'\0\x08'
    assert first[:4] == rest[:4] == ok + b'\0\xee'
    assert len(first[4:] + rest[4:]) == 238 and journal.read_bytes() == committed
    # A second request changes two fields in one composite. Reopen and verify
    # that age and name retain independent heights and the prior root remains readable.
    values = [(0, b'\x03Jane'), (1, integer(29))]
    both = patch(doc_id, *values)
    def head(generation, which):
        return bytes([1, 22, generation, which]) + doc_id

    old_tip, = exchange(client, journal, head(0, 2))
    assert exchange(client, journal, both) == [ok]
    name_tip, age_tip, tip, previous = exchange(client, journal, head(0, 0), head(0, 1),
                                                head(0, 2), head(1, 2))
    assert previous == old_tip
    assert [int.from_bytes(v[2:10], 'big') for v in (name_tip, age_tip, tip)] == [2, 3, 3]
    assert tip[46:] != creation_root and tip[46:] != previous[46:]
    print(doc_id.decode(), 'creation root', creation_root.decode(), 'current head', tip[46:].decode())
    delete = bytes([1, 25]) + doc_id
    retained = bytes([1, 26, 1]) + doc_id
    assert exchange(client, journal, delete) == [ok]
    sealed = journal.read_bytes()
    hidden, last_age, again, recreate, before, tombstone, last_name_tip, last_age_tip = exchange(
        client, journal, get, retained, delete, create(*fields), head(1, 2), head(0, 2), head(0, 0), head(0, 1))
    assert hidden == again == b'\0\x07' and recreate == b'\0\x14'
    assert last_age == ok + b'\1' + integer(29) and before == tip
    assert tombstone[2:10] == (4).to_bytes(8, 'big') and (last_name_tip, last_age_tip) == (name_tip, age_tip)
    assert journal.read_bytes() == sealed
    print('Deleted at', tombstone[46:].decode(), 'with both field heads retained.')
