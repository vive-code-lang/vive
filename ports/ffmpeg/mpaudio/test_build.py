from difflib import unified_diff
from pathlib import Path
import os
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from ports.ffmpeg.mpaudio.build import install_registered


def test_recompose_changed_and_withdrawn_registrations(tmp_path):
    stock, src = tmp_path / 'stock', tmp_path / 'checked'
    stock.mkdir()
    for name in ('configure', 'decoder.c', 'encoder.c'):
        (stock / name).write_text('stock\n')
    shutil.copytree(stock, src)
    env = os.environ | {'GIT_CEILING_DIRECTORIES': str(tmp_path)}

    def registration(name, text):
        patch = tmp_path / (name + '.patch')
        patch.write_text(''.join(unified_diff(['stock\n'], [text + '\n'], 'a/' + name, 'b/' + name)))
        return patch

    decoder = registration('decoder.c', 'first')
    install_registered(stock, src, [decoder, registration('encoder.c', 'extra')], env)
    decoder = registration('decoder.c', 'revised')
    install_registered(stock, src, [decoder], env)
    assert (src / 'decoder.c').read_text() == 'revised\n'
    assert (src / 'encoder.c').read_text() == 'stock\n'
    os.utime(src / 'decoder.c', (1234, 1234))
    install_registered(stock, src, [decoder], env)
    assert (src / 'decoder.c').stat().st_mtime == 1234
