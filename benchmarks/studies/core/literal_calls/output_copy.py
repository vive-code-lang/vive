"""Replay the genesis writer and the HTTP response with a single restored copy guard."""
import ctypes
import gzip
import json
from pathlib import Path
import re
import subprocess

from benchmarks.studies.core.compiler_exports.copy_control import restore_copy
from benchmarks.studies.core.literal_calls.sources import HERE
from benchmarks.studies.core.resources.issuer import elf


def cbor_histories(obj, cc, check_only):
    captured = json.loads(gzip.decompress((HERE / 'cbor-cases.json.gz').read_bytes()))
    folder = obj.parent
    cids = folder / 'two-real-cids.bin'
    cids.write_bytes(bytes.fromhex(captured['cids']))
    client = folder / 'cbor-client'
    subprocess.run([cc, '-std=c11', '-O2', HERE / 'cbor_client.c', obj, '-o', client], check=True)
    result = {}
    for name, case in captured['cases'].items():
        command = [client, cids, *map(str, case['arguments'])]
        expected = bytes.fromhex(case['stdout'])
        counts = []
        for index in range(1 if check_only else 2):
            run = command
            profile = folder / f'{name}-{index}.callgrind'
            if not check_only:
                run = ['valgrind', '--tool=callgrind', '--collect-atstart=no',
                       '--toggle-collect=vive_genesis_composite',
                       '--log-file=' + str(profile.with_suffix('.log')),
                       '--callgrind-out-file=' + str(profile), *command]
            if subprocess.check_output(run) != expected:
                raise ValueError(f'{name} changed the original status, length, 512 output bytes or 128 scratch bytes')
            if not check_only:
                counts.append(int(re.search(r'(?m)^totals: (\d+)$', profile.read_text())[1]))
        result[name] = {'result': expected.split(b'\n', 1)[0].decode(), 'worker_Ir': counts}
    return result


def http_histories(obj, cc):
    image = obj.with_suffix('.so')
    subprocess.run([cc, '-shared', obj, '-o', image], check=True)
    call = ctypes.CDLL(str(image)).vive_natural_http_response
    byte = ctypes.c_uint8
    word = ctypes.c_uint64
    ptr = ctypes.POINTER(byte)
    call.argtypes = [word, ptr, ctypes.c_size_t, ptr, ctypes.c_size_t, ctypes.POINTER(word)]
    call.restype = ctypes.c_bool
    result = []
    for status in (200, 204, 400, 404, 409, 500, 999):
        for body in (b'', b'{"ok":true}', bytes(range(256)), bytes(8193)):
            source = (byte * len(body)).from_buffer_copy(body)
            for capacity in (0, 31, 95, 128, 512):
                dest = (byte * 512)(*([0xa5] * 512))
                written = word(9999)
                accepted = call(status, source, len(body), dest, capacity, ctypes.byref(written))
                wire = bytes(dest)
                if accepted and wire[:written.value].split(b'\r\n\r\n', 1)[1] != body:
                    raise ValueError('accepted HTTP response changed its payload')
                result.append((accepted, written.value, wire))
    return result


def measure(case, folder, issuers, objects, args, compile_object):
    repaired = folder / 'copy-guard'
    repaired.mkdir(exist_ok=True)
    unit = repaired / 'unit.c'
    unit.write_text(restore_copy((folder / 'before/unit.c').read_text(), (folder / 'after/unit.c').read_text()))
    matched = compile_object(unit, issuers['after'], args, 'clang-O2')
    arms = {name: modes['clang-O2'] for name, modes in objects.items()}
    arms['copy-guard'] = matched
    observations = {}
    text = {}
    gold = None
    for role, obj in arms.items():
        section = obj.with_suffix('.text')
        subprocess.run(['objcopy', '--dump-section', '.text=' + str(section), obj], check=True)
        text[role] = section.read_bytes()
        row = {'object': elf(obj)}
        if case == 'cbor':
            row['histories'] = cbor_histories(obj, args.cc, args.check_only)
        else:
            values = http_histories(obj, args.cc)
            if gold is None:
                gold = values
            elif values != gold:
                raise ValueError(f'{role} changed the complete HTTP response or a refusal')
            row['histories'] = {'calls': len(values), 'accepted': sum(ok for ok, _, _ in values),
                                'checked_destination_bytes_per_call': 512}
        observations[role] = row
    return {'arms': observations, 'identical_pre_and_repaired_text': text['before'] == text['copy-guard'],
            'identical_original_pair_text': text['parent'] == text['candidate']}
