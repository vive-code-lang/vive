"""Compare the registered decoder's 576 spectrum words and exponents before stereo."""
import json
import os
import subprocess

from ports.ffmpeg.mpaudio.reference_float import client
from ports.ffmpeg.mpaudio.registered_quantized import replace


def before_stereo(source):
    source = replace(source, "/* main layer3 decoding function */",
                     '#include "reference_float.h"\n\n/* main layer3 decoding function */')
    stock = "            huffman_decode(s, g, exponents, bits_pos + g->part2_3_length);"
    registered = """            ret = huffman_decode(s, g, exponents, bits_pos + g->part2_3_length, use_vive);
            if (ret < 0)
                return ret;"""
    call = registered if registered in source else stock
    return replace(source, call, call + '\n            record_spectrum("pre_stereo",s,g,gr,ch,exponents,g->sb_hybrid);')


def capture(exe, path):
    env = os.environ | {"SPECTRAL_DATA": "spectral.f32le", "SPECTRAL_META": "granules.jsonl",
                        "SPECTRAL_EXP": "exponents.s16le", "SPECTRAL_INPUT": json.dumps(path.name)}
    result = subprocess.run([exe, "mp3float", "fltp", path, "out.pcm"], cwd=exe.parent, env=env,
                            check=True, capture_output=True)
    return (result.stdout, *((exe.parent / name).read_bytes() for name in
                             ("out.pcm", "granules.jsonl", "spectral.f32le", "exponents.s16le")))


def compare(stock, checked, inputs, work, cc):
    stock_api = client(stock, work / "stock", cc, False, True, before_stereo)
    checked_api = client(checked, work / "checked", cc, False, True, before_stereo)
    rows = []
    for path in inputs:
        reference = capture(stock_api, path)
        actual = capture(checked_api, path)
        ref_rows, got_rows = ([json.loads(line) for line in output[2].splitlines()] for output in (reference, actual))
        granules = len(ref_rows)
        assert granules == len(got_rows)
        inactive_gains = 0
        for ref, got in zip(ref_rows, got_rows):
            # Unswitched blocks omit subblock_gain. FFmpeg retains the previous
            # values in storage, but no exponent uses them.
            if ref["block"] == got["block"] == 0:
                inactive_gains += ref.pop("subgain") != got.pop("subgain")
            assert ref == got, (path.name, ref, got)
        for index, field in ((0, "API"), (1, "PCM"), (3, "spectrum"), (4, "exponents")):
            expected, got = reference[index], actual[index]
            assert expected == got, (path.name, field, next((i for i, (a, b) in enumerate(zip(expected, got))
                                                           if a != b), min(len(expected), len(got))))
        assert granules and len(reference[3]) == granules * 576 * 4 and len(reference[4]) == granules * 576 * 2
        rows.append(dict(input=path.name, granules=granules, spectral_words=granules * 576, exponents=granules * 576,
                         unused_subgain_differences=inactive_gains))
    return rows
