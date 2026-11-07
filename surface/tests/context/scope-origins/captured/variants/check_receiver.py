# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent frozen JSON controls; prohibit targets, encoding and staging."""
import argparse
import base64
import builtins
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from unittest.mock import patch

PREFIX = 'surface/tests/context/scope-origins/captured/variants/'
IDENTITIES = {
 'N04-absolute-label': '90b33ecdcd65ae60e35b954f6c0859d52b08ad60',
 'N04-omitted-trace': 'bff853a9f59061cfd212efc58fd2d2f75e6e685e',
 'N08-closed-session': 'ff35b3d558b8ec6c78cc6789d932943520c564e6',
}


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def wire(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode() + b'\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    directory = args.root / PREFIX
    recipe_path = Path(__file__).resolve().with_name('receiver.py')
    fixed = dict(CASES='4897e77db04fb7a5d2892bc23023df2e2b189317',
                 POSITIVES='7be2a6df33581d7c2fd7f9133f7df1064dbf75b4',
                 identities='293005d09872ba50f1e5ce9a33b249552eccf31c')
    originals = {name: (directory / (name + '.json')).read_bytes() for name in fixed}
    for name, raw in originals.items():
        need(blob(raw) == fixed[name], 'independent fixed fixture changed')
    cases = json.loads(originals['CASES']); positives = json.loads(originals['POSITIVES'])
    anchors = {row['id']: row for row in positives['records']}
    facts_raw = (args.root / 'surface/tests/context/scope-origins/captured/FACTS.json').read_bytes()
    need(blob(facts_raw) == 'ec3c19bb763735478d87ea6439c626f4cb8547bb', 'original full fact fixture changed')
    original_facts = {row['id']: row for row in json.loads(facts_raw)['records']}
    for name, row in anchors.items():
        need(row['original_full_record'] == original_facts[name], 'manual anchor changed original fact')
    guards = dict(process=0, encoder=0, language=0, member_exec=0, writes=0, network=0)
    results = []; validations = dict(healthy=0, fault=0, rejected=0); active = False
    def deny(kind):
        def blocked(*unused, **unused_kw):
            guards[kind] += 1
            raise RuntimeError('forbidden pure receiver operation: ' + kind)
        return blocked
    real_import = builtins.__import__
    def imports(name, *rest, **kw):
        if name in ('surface', 'core') or name.startswith(('surface.', 'core.')):
            return deny('language')(name)
        return real_import(name, *rest, **kw)
    def audit(event, values):
        if not active:
            return
        if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec', 'os.fork'):
            deny('process')()
        if event.startswith('socket.'):
            deny('network')()
        if event == 'open' and type(values[2]) is int and values[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND):
            deny('writes')()
        if event in ('os.mkdir', 'os.chmod', 'os.rename', 'os.remove', 'os.rmdir', 'os.symlink', 'os.link'):
            deny('writes')()
        if event == 'exec':
            filename = values[0].co_filename
            if filename != str(recipe_path) and ('/surface/' in filename or '/core/' in filename or filename.startswith('vive-captured://')):
                deny('member_exec')()
    sys.addaudithook(audit)
    state = dict(status='preparing-pure-variant-receiver', optimization=sys.flags.optimize, first_failure=None)
    try:
        active = True
        with patch.object(subprocess, 'Popen', deny('process')), patch.object(base64, 'b64encode', deny('encoder')), patch.object(builtins, '__import__', imports):
            spec = importlib.util.spec_from_file_location('_private_variant_receiver', recipe_path)
            module = importlib.util.module_from_spec(spec); sys.modules[spec.name] = module; spec.loader.exec_module(module)
            reader = module.Receiver(args.root)
            for case in cases['variants']:
                variant = case['id']; anchor = anchors[case['positive_anchor']]
                request = deepcopy(anchor['request'])
                need(reader.expected_request(variant) == request, 'independent request differs')
                for mode in (0, 1):
                    healthy = deepcopy(anchor['expected_by_mode'][str(mode)]['expected_outer'])
                    # Only this one independently specified field is substituted.
                    fault = deepcopy(case['expected_by_mode'][str(mode)]['expected_outer_template'])
                    fault['installation'] = IDENTITIES[variant]
                    need(len(wire(healthy)) == anchor['expected_by_mode'][str(mode)]['wire_utf8_bytes_including_LF'], 'full healthy wire length changed')
                    need(len(wire(fault)) == case['expected_by_mode'][str(mode)]['length_screen_utf8_bytes_including_LF_for_any40_ascii_blob'], 'full fault wire length changed')
                    def healthy_positive():
                        actual = reader.receive(variant, mode, 'healthy', sent_request=request,
                            returncode=0, stdout=wire(healthy), stderr=b'')
                        need(actual == healthy and actual['result']['facts'] == original_facts[anchor['id']]['expected_facts'], 'complete independent healthy mismatch')
                        validations['healthy'] += 1
                    def reject(label, *, value=None, raw=None, reason, kind='fault', sent=None, rc=0, stderr=b''):
                        healthy_positive()
                        try:
                            reader.receive(variant, mode, kind, sent_request=request if sent is None else sent,
                                returncode=rc, stdout=wire(value) if raw is None else raw, stderr=stderr)
                        except module.ReceiverError as error:
                            need(error.reason == reason, 'wrong refusal ' + label + ': ' + error.reason)
                        else:
                            raise ValueError('accepted ' + label)
                        validations['rejected'] += 1; results.append(variant + '/' + str(mode) + '/' + label)
                    healthy_positive()
                    actual = reader.receive(variant, mode, 'fault', sent_request=request, returncode=0, stdout=wire(fault), stderr=b'')
                    need(actual == fault, 'complete independent fault mismatch'); validations['fault'] += 1
                    need(reader.expected_reply(variant, mode, 'healthy') == healthy and reader.expected_reply(variant, mode, 'fault') == fault, 'expectation API changed frozen literals')
                    for earlier in ('provider-rejected', 'bridge-state-changed', 'reply-budget', 'source-mismatch' if case['reason'] != 'source-mismatch' else 'ambiguous-origin'):
                        bad = deepcopy(fault); bad['result']['reason'] = earlier
                        reject('earlier-cause-' + earlier, value=bad, reason='fault-result')
                    for label, update, reason in (
                        ('healthy-profile', lambda x: x.update(installation=positives['healthy_installation']), 'capture-identity'),
                        ('other-variant-profile', lambda x: x.update(installation=next(v for k, v in IDENTITIES.items() if k != variant)), 'capture-identity'),
                        ('unfulfilled-slot', lambda x: x.update(installation=case['expected_by_mode'][str(mode)]['unfulfilled_slots'][0]), 'capture-identity'),
                        ('configured-Boolean', lambda x: x.update(configured_members=True), 'capture-identity'),
                        ('missing-loaded-member', lambda x: x['loaded_members'].pop(), 'loaded-members'),
                        ('loaded-order', lambda x: x['loaded_members'].reverse(), 'loaded-members'),
                        ('runtime-Boolean-integer', lambda x: x['runtime'].update(optimize=bool(mode)), 'runtime'),
                        ('runtime-extra-field', lambda x: x['runtime'].update(extra=0), 'runtime'),
                        ('outer-extra-field', lambda x: x.update(extra=0), 'outer-shape'),
                        ('admission-leak', lambda x: x['result'].update(core_admission='checked'), 'fault-result'),
                    ):
                        bad = deepcopy(fault); update(bad); reject(label, value=bad, reason=reason)
                    for key, value in (('facts', healthy['result']['facts']), ('dependencies', healthy['result']['dependencies']), ('checked_queries', 2)):
                        bad = deepcopy(fault); bad['result'][key] = value
                        reject('partial-' + key, value=bad, reason='fault-result-shape')
                    framed = wire(fault)
                    for label, raw, reason in (
                        ('over16KiB-full-W', framed[:-1] + b' ' * (16385 - len(framed)) + b'\n', 'wire-budget'),
                        ('missing-LF', framed[:-1], 'wire-framing'),
                        ('extra-LF', framed + b'\n', 'wire-framing'),
                        ('truncated-frame', framed[:len(framed)//2] + b'\n', 'json-profile'),
                        ('focused-only-result', wire(fault['result']), 'outer-shape'),
                        ('invalid-UTF8', b'\xff\n', 'json-profile'),
                    ):
                        reject(label, raw=raw, reason=reason)
                    bad = deepcopy(healthy); bad['result']['facts']['live'][0]['type'] = 'Code'
                    reject('full-fact-owner-scalar-substitution', value=bad, reason='facts', kind='healthy')
                    bad = deepcopy(healthy); bad['result']['dependencies']['query']['requested_artifact'] += '.other'
                    reject('query-path-no-normalization', value=bad, reason='dependencies', kind='healthy')
                    sent = deepcopy(request); sent['trace_authored_origins'] = True
                    reject('new-request-selector', value=fault, sent=sent, reason='request-association')
                    reject('nonzero-exit', value=fault, rc=1, reason='process-result')
                    reject('stderr', value=fault, stderr=b'diagnostic', reason='process-result')
                    reject('fractional-response', raw=framed.replace(b'"configured_members":43', b'"configured_members":43.0'), reason='json-profile')
                    reject('duplicate-response-key', raw=framed.replace(b'"configured_members":43', b'"configured_members":43,"configured_members":43'), reason='json-profile')
                    # A complete typed W at the exact cap is admitted; no partial rescue.
                    exact_cap = framed[:-1] + b' ' * (16384 - len(framed)) + b'\n'
                    need(reader.receive(variant, mode, 'fault', sent_request=request, returncode=0, stdout=exact_cap, stderr=b'') == fault, 'complete exact-cap W refused')
            module.same(reader._cases, {row['id']: row for row in cases['variants']}, 'mutated-frozen-nulls')
            for name, raw in originals.items():
                need((directory / (name + '.json')).read_bytes() == raw, 'frozen data mutated')
            need(not any(guards.values()), 'forbidden operation attempted')
            need(not any(name in ('surface', 'core') or name.startswith(('surface.', 'core.')) for name in sys.modules), 'language imported')
            state.update(status='passed-pure-three-variant-receiver', guards=guards, validations=validations,
                checks=results, manual_wire_anchors=4, manual_fault_templates=6, exact_cap_full_W=6,
                frozen_nulls_unchanged=True, receiver_blob=blob(recipe_path.read_bytes()),
                actual_workers_queries_encoding_staging_OS_builds_native_models=0,
                limits='Independent manual JSON only, exact3 identity substitutions; no causal/runtime/launch or full13 qualification.')
    except BaseException as error:
        state.update(status='failed-pure-variant-receiver', guards=guards,
                     first_failure=dict(type=type(error).__name__, message=str(error)))
        raise
    finally:
        active = False
        args.output.write_text(json.dumps(state, indent=2) + '\n')
    print('PASS: ' + str(validations['rejected']) + ' full-W refusals with adjacent healthy literals; all guards zero')


if __name__ == '__main__':
    main()
