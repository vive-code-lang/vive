# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Closed saved-data controls; no Source, worker, query or runtime qualification."""
import argparse
import builtins
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import types

HERE = Path(__file__).resolve().parent
RELATIVE = Path('surface/tests/context/scope-origins/captured/parser95df/positives')
CONSUMER_BYTES = 10783
CONSUMER_BLOB = 'f49cd696b80ec863b743909f67a93792ae993355'
ACTORS = ('P01/m0', 'P02/m0', 'P03/m0', 'P04/m0', 'P01/m1', 'P02/m1', 'P03/m1', 'P04/m1')


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False).encode('utf-8')+b'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[6])
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    directory = root/RELATIVE
    # Explicit setup exception: execute only the qualified pure consumer's
    # pinned immutable source buffer before guards, bypassing source/pyc loaders.
    sys.path.insert(0, str(root))
    import surface.tools
    source_path = root/'surface/tools/custody_observation.py'
    with source_path.open('rb') as stream:
        consumer_raw = stream.read(CONSUMER_BYTES+1)
    if len(consumer_raw) != CONSUMER_BYTES or blob(consumer_raw) != CONSUMER_BLOB:
        raise ValueError('qualified consumer source differs')
    consumer = types.ModuleType('surface.tools.custody_observation')
    consumer.__file__ = str(source_path)
    exec(compile(consumer_raw, str(source_path), 'exec', dont_inherit=True), consumer.__dict__)
    sys.modules[consumer.__name__] = consumer
    surface.tools.custody_observation = consumer
    forbidden = dict(process=0, language_import=0, capture_encoder_import=0, network=0, write=0)
    original_import = builtins.__import__

    def refuse(category):
        forbidden[category] += 1
        raise RuntimeError('pure fixture controls forbid '+category)

    def guarded_import(name, globals=None, locals=None, fromlist=(), level=0):
        permitted = (name == 'surface.tools' and tuple(fromlist) == ('custody_observation',))
        if (name == 'surface' or name.startswith('surface.') or name == 'compiler' or name.startswith('compiler.')) and not permitted:
            refuse('language_import')
        if name.split('.')[0] in ('base64', 'subprocess', 'threading', '_thread', 'signal'):
            refuse('capture_encoder_import')
        return original_import(name, globals, locals, fromlist, level)

    def audit(event, values):
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg') or event.startswith('os.exec'):
            refuse('process')
        if event.startswith('socket.'):
            refuse('network')
        if event == 'open':
            mode, flags = values[1], values[2]
            if (type(mode) is str and any(c in mode for c in 'wax+')) or (
                    type(flags) is int and flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND)):
                refuse('write')

    sys.dont_write_bytecode = True
    builtins.__import__ = guarded_import
    sys.addaudithook(audit)
    reader_path = HERE/'reader.py'
    with reader_path.open('rb') as stream:
        reader_raw = stream.read(32769)
    if len(reader_raw) > 32768:
        raise ValueError('reader source budget')
    module = types.ModuleType('_parser95df_fixture_reader')
    module.__file__ = str(reader_path)
    exec(compile(reader_raw, str(reader_path), 'exec', dont_inherit=True), module.__dict__)
    reader = module.Reader(root)

    # Independent assembly from frozen data, never reader.expected_reply.
    with (directory/'MANIFEST.json').open('rb') as stream:
        manifest_raw = stream.read(1134)
    if len(manifest_raw) != 1133 or blob(manifest_raw) != 'dd831c35f40f615dda45b4826a40c45ad7c44016':
        raise ValueError('independent manifest differs')
    data = {}
    for row in json.loads(manifest_raw)['files']:
        with (directory/row['path']).open('rb') as stream:
            raw = stream.read(row['bytes']+1)
        if len(raw) != row['bytes'] or blob(raw) != row['blob']:
            raise ValueError('independent payload differs')
        data[row['path']] = json.loads(raw)
    actors = data['ACTORS.json']['actors']
    if tuple(row['id'] for row in actors) != ACTORS:
        raise ValueError('independent actor order differs')
    manual = {row['id']:row['expected_facts'] for row in data['ORIGINAL-POSITIVES.json']['records']}
    originals = []
    for row in actors:
        deps = deepcopy(data['DEPENDENCY-BASE.json']['base']); deps.update(deepcopy(row['dependency_values']))
        result = deepcopy(data['DEPENDENCY-BASE.json']['result_base'])
        result.update(facts=deepcopy(manual[row['manual_id']]), dependencies=deps)
        value = deepcopy(data['HEADERS.json']['by_mode'][str(row['mode'])]); value['result'] = result
        raw = wire(value); framing = row['expected_reply_framing']
        if (len(raw), blob(raw), hashlib.sha256(raw).hexdigest()) != (framing['bytes'],framing['blob'],framing['sha256']):
            raise ValueError('independent complete reply framing differs')
        if wire(reader.expected_request(row['id'])) != wire(row['request']) or wire(reader.expected_reply(row['id'])) != raw:
            raise ValueError('expected-data API differs from manual assembly')
        originals.append((row, value))

    positives = refusals = 0
    controls = []

    def positive(row, value, raw=None):
        nonlocal positives
        facts = reader.receive(row['id'], sent_request=deepcopy(row['request']), returncode=0,
                               stdout=wire(value) if raw is None else raw, stderr=b'')
        if wire(facts) != wire(manual[row['manual_id']]):
            raise ValueError('full independent manual facts differ')
        positives += 1
        return facts

    def negative(row, good, label, reason, *, value=None, raw=None, request=None, actor=None, rc=0, err=b''):
        nonlocal refusals
        positive(row, good)
        try:
            reader.receive(row['id'] if actor is None else actor,
                sent_request=deepcopy(row['request']) if request is None else request,
                returncode=rc, stdout=wire(good if value is None else value) if raw is None else raw, stderr=err)
        except module.ReaderError as error:
            if error.reason != reason:
                raise ValueError(label+': wrong cause '+error.reason) from error
        else:
            raise ValueError('accepted '+label)
        refusals += 1; controls.append(dict(actor=row['id'],control=label,reason=reason))
        positive(row, good)

    for row, value in originals:
        positive(row, value)
        request=deepcopy(row['request']);request['selection']['function_span'][1]=True
        negative(row,value,'Boolean request selector','request-association',request=request)
        request=deepcopy(row['request']);request['trace_authored_origins']=True
        negative(row,value,'offered request hook','request-association',request=request)
        changed=deepcopy(value);changed['installation']='0'*40
        negative(row,value,'foreign data profile','header',value=changed)
        changed=deepcopy(value);changed['result']['dependencies']['capture']['objects'][-1][1]='0'*40
        negative(row,value,'changed complete source map','dependencies',value=changed)
        changed=deepcopy(value);changed['result']['facts']['domains']['Byte'][1]=64
        negative(row,value,'structural-but-not-manual facts','fixture-reply',value=changed)
        other=next(v for a,v in originals if a['id']!=row['id'] and a['mode']==row['mode'])
        negative(row,value,'sibling actor frame','dependencies',value=other)
        reader.expected_request(row['id']).clear()
        reader.expected_reply(row['id'])['result']['facts'].clear()
        positive(row,value).clear();positive(row,value)

    row,value=originals[0];raw=wire(value)
    exact=raw[:-1]+b' '*(16384-len(raw))+b'\n'
    positive(row,value,exact)
    negative(row,value,'whole frame overflow','wire-budget',raw=exact[:-1]+b' \n')
    negative(row,value,'overflow before UTF-8','wire-budget',raw=exact+b'\xff')
    negative(row,value,'inner result only','header',value=value['result'])
    negative(row,value,'missing final LF','wire-framing',raw=raw[:-1])
    negative(row,value,'Boolean exit','process-result',rc=False)
    request=deepcopy(row['request']);request['selection']['function']=3.0
    negative(row,value,'equal-value float request ordinal','request-association',request=request)
    for actor in ('P05/m0','P01/m2','../P01/m0',True):
        negative(row,value,'unknown actor '+str(actor),'actor-selection',actor=actor)
    if any(forbidden.values()):
        raise ValueError('forbidden operation attempted')
    print(json.dumps(dict(status='passed-parser95df-positive-fixture-reader',actors=8,
        positive_receives=positives,corruption_refusals=refusals,exact_16384_frames=1,
        reader_blob=blob(reader_raw),consumer_setup=dict(bytes=len(consumer_raw),blob=blob(consumer_raw),
            execution='pinned pure consumer compiled before guards; namespace setup only, no Source imports'),
        expected_wire_hashes='independent canonical assembly only; received whitespace is not normalized',
        forbidden=forbidden,actual_workers=0,actual_queries=0,controls=controls),indent=2))


if __name__ == '__main__':
    main()
