"""Two layouts of the same byte reader, value policy and public clients."""
import json
import os
from pathlib import Path
import tempfile

from core.tests.integration.reference_cases import Frame, check_native, load_frame_image

CORE = Path(__file__).resolve().parents[3] / 'core'
RECORDS = CORE.parent / 'surface/tests/records'
GRAPH = RECORDS / 'byte-modules/typed'


def standalone():
    """Keep local helpers private when moving them into the caller's file."""
    lines = []
    for name in ('shapes', 'policy', 'reader', 'client'):
        for line in (GRAPH / (name + '.vive')).read_text().splitlines():
            if line.startswith(('import shapes', 'import policy', 'import reader', 'pub import reader')):
                continue
            if name != 'client' and not line.startswith(('pub record Header', 'pub type Reply', 'pub fn inspect')):
                line = line.removeprefix('pub ')
            lines.append(line)
    return '\n'.join(lines) + '\n'


def replay(source, packet):
    rows = json.loads((RECORDS / packet / 'CASES.json').read_text())['normal']
    frames = [Frame(r['entry'], (), bytes(r['bytes']), tuple(r['inputs']), r['words'] is not None,
                    bytes(r['final_bytes']), r['words'][0] if r['words'] else None) for r in rows]
    with tempfile.TemporaryDirectory() as directory:
        image = load_frame_image(CORE, os.environ.get('CC', 'cc'), Path(directory), source,
                                 frames, 'vive_header_', ['-O2'])
        check_native(image, 'vive_header_', frames, left=b'L', right=b'R')
