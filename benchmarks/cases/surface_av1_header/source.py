"""Lower the qualified byte-view client once for both Core compiler revisions."""
import importlib
import json
import sys


def write_source(root, work):
    sys.path.insert(0, str(root))
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.frontend import Checked, Emitter
    evidence = importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.evidence')
    record = json.loads((root/'docs/research/results/borrowed-byte-calls/header-costs.json').read_text())
    declarations = next(c for c in evidence.expand(record)['commands'] if c['label'] == 'declarations')
    provider = root/'ports/ffmpeg/av1_obu/header.vive'
    library = CoreLibrary(provider, json.loads(declarations['stdout']), work,
                          experimental_word_outcomes=True, experimental_byte_views=True)
    client = root/'surface/tests/libraries/borrowed-bytes/av1/costs/program.vive'
    checked = Checked(client.read_text(), library)
    core, _ = Emitter(checked).program_export('header')
    source = work/'header.vive'
    source.write_text(core)
    return source
