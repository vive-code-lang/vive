"""Page committed creation IDs across updates, retirement and a cold reopen."""
from functools import partial
from pathlib import Path
import sys
import tempfile

from natural_wire import bind_schema, create, exchange, integer, patch


def page(cursor):
    return b'\x01\x24' + cursor.to_bytes(8, 'big')


client = Path(sys.argv[1]).resolve()
version = 'bafyreihsneodeja4lfer5puptim3lkwvketyckrmkhfpgxm67ch5wenjwq'
with tempfile.TemporaryDirectory() as folder:
    request = partial(exchange, client, Path(folder) / 'people', mode='--canonical')
    assert request(page(0), page(1), b'\x01\x24') == [bytes(10), b'\x00\x01', b'\x00\x01']
    creates = [create((0, b'\x03' + name.encode()), (1, integer(i)))
               for i, name in enumerate(('Ana', 'Bo', 'Cy', 'Dee', 'Eli', 'Flo', 'Gia'))]
    bound, *made = request(bind_schema(version, (3, 'name'), (1, 'age')), *creates)
    assert bound == bytes(10) and all(reply[:2] == bytes(2) for reply in made)
    ids = [reply[2:42] for reply in made]
    changed, retired = request(patch(ids[0], (1, integer(42))), b'\x01\x19' + ids[1])
    assert changed[:2] == retired[:2] == bytes(2)
    first, = request(page(0))
    assert first == bytes(2) + (7).to_bytes(8, 'big') + b''.join(ids[:6])
    tail, = request(page(int.from_bytes(first[2:10], 'big')))
    assert tail == bytes(2) + (10).to_bytes(8, 'big') + ids[6]
    assert request(page(10), page(11)) == [tail[:10], b'\x00\x01']
