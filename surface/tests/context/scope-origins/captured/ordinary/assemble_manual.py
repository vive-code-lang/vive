"""Assemble ordinary saved-data expectations from frozen equations, not a reader."""
import argparse
import copy
import hashlib
import json
from pathlib import Path, PurePosixPath

HERE = 'surface/tests/context/scope-origins/captured/'
ORDINARY = HERE + 'ordinary/'
PINS = {
    HERE + 'FACTS.json': 'ec3c19bb763735478d87ea6439c626f4cb8547bb',
    HERE + 'PROVIDER.json': '58cd334ea3f396f7c7cdb41bc7c680a9536f9071',
    HERE + 'ENVELOPE.json': '548f60fe0c84cd5818c506db495e1eb6c93f090f',
    HERE + 'approval.json': '86beba47be8d0527f4b827c1cded92b6558d9323',
    HERE + 'runtime-selection.json': 'e075bb250e9d4d690d1dba2461a3d4c7704c2039',
    ORDINARY + 'FREEZE.json': '2be01e2f14008b2eb5128746f4d9a06bf4c10721',
    ORDINARY + 'selection.json': 'e5f9333da27262261736e4968d9074dc1c09b7f4',
    ORDINARY + 'calibration-transport.json': '9ebfa535715f4a11695e1fa30e600beaa2ed59a6',
    ORDINARY + 'calibration-diagnostic.json': '959c4525ccdd4ff5ffbddd54a2ca0f6a306d3acd',
}


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    data = {}
    for path, expected in PINS.items():
        raw = (args.root / path).read_bytes()
        if blob(raw) != expected:
            raise ValueError('manual input changed: ' + path)
        data[path] = json.loads(raw)
    for row in data[ORDINARY + 'FREEZE.json']['files']:
        path = ORDINARY + row['path']
        raw = (args.root / path).read_bytes()
        if blob(raw) != row['blob'] or len(raw) != row['bytes']:
            raise ValueError('manual packet input changed: ' + path)
        data[path] = json.loads(raw) if path.endswith('.json') else raw
    cases, stages = data[ORDINARY + 'CASES.json'], data[ORDINARY + 'STAGES.json']
    facts = {row['id']: row for row in data[HERE + 'FACTS.json']['records']}
    provider, envelope = data[HERE + 'PROVIDER.json'], data[HERE + 'ENVELOPE.json']
    approval, runtime = data[HERE + 'approval.json'], data[HERE + 'runtime-selection.json']
    selected = data[ORDINARY + 'selection.json']
    transport = data[ORDINARY + 'calibration-transport.json']
    diagnostic = data[ORDINARY + 'calibration-diagnostic.json']
    workers = []
    for row in cases['positives'] + cases['negative_workers']:
        for mode in (0, 1):
            request = copy.deepcopy(row['request'])  # Includes the intentional float11.0.
            record = dict(case_id=row['id'], mode=mode, sent_request=request,
                          rc=row.get('expected_outer_exit', 0), stderr='')
            if row.get('expected_outer_exit') == 2:
                record.update(reply=json.loads(row['expected_outer']['stdout']),
                              stdout_exact=row['expected_outer']['stdout'])
            elif 'fact' not in row:
                record['reply'] = dict(status='ok', installation=selected['installation']['identity'],
                    configured_members=43, loaded_members=stages[row['expected_loaded_set']],
                    runtime=runtime['runtimes'][str(mode)], result=row['expected_inner'])
            else:
                fact = facts[row['fact']]
                source = request['source']
                source_raw = data[ORDINARY + row['fixture']]
                host = runtime['runtimes'][str(mode)]
                slots = {
                    '$EXTERNALLY_APPROVED_PROFILE_CANONICAL_GIT_BLOB': selected['installation']['identity'],
                    '$ROOT_FROZEN_EXACT_VERSION_TRIPLE': host['version'], '$MODE_0_OR_1': mode,
                    '$ROOT_FROZEN_COMPLETE_SYS_FLAGS_FOR_THIS_ARGV': host['flags'],
                    '$ROOT_FROZEN_COMPLETE_XOPTIONS': host['xoptions'],
                    '$ROOT_FROZEN_COMPLETE_ISOLATED_SYS_PATH': host['import_paths'],
                    '$ROOT_FROZEN_COMPLETE_WARNOPTIONS': host['warnoptions'],
                    '$ROOT_FROZEN_FILESYSTEM_ENCODING': host['filesystem_encoding'],
                    '$EXACT_COMPLETE_LITERAL_CASE_FACTS': fact['expected_facts'],
                    '$SUM_ALL_43_KNOWN_APPROVED_MEMBER_BYTES': 493257,
                    '$EXACT_SORTED_43_MODULE_BLOB_PAIRS_FROM_EXTERNAL_APPROVAL':
                        [[r['module'], r['blob']] for r in approval['members']],
                    '$CASE_SOURCE_REQUESTED': source, '$CASE_SOURCE_CANONICAL': source,
                    '$FROZEN_EDITION_BYTES': len(source_raw), '$FROZEN_EDITION_BLOB': blob(source_raw),
                    '$CASE_ROOT/providers/reader.vive': request['provider'],
                    '$PROVIDER_JSON_SOURCE_BYTES': provider['source']['bytes'],
                    '$PROVIDER_JSON_SOURCE_BLOB': provider['source']['blob'],
                    '$PROVIDER_JSON_CANONICAL_INTERFACE_BLOB': provider['interface_canonical_blob'],
                    '$PROVIDER_JSON_CANONICAL_INTERFACE_BYTES': provider['interface_canonical_bytes'],
                    '$ROOT_SELECTED_HISTORICAL_ELF': request['artifact'],
                    '$ROOT_SELECTED_HISTORICAL_OWNER_RECORD': request['build_record'],
                    '$EXACT_SENT_CASE_SELECTION': request['selection'],
                    '$CASE_SOURCE_CANONICAL_PARENT': str(PurePosixPath(source).parent),
                    '$EXACT_CASE_LOGICAL_BASENAME': fact['source']['logical_parse_name'],
                }

                def bind(value):
                    if type(value) is dict:
                        return {key: bind(child) for key, child in value.items()}
                    if type(value) is list:
                        return [bind(child) for child in value]
                    if type(value) is str and value.startswith('$'):
                        return slots[value]
                    return value

                record['reply'] = bind(envelope['success'])
                record['reply']['result']['dependencies']['limits'].update(request.get('limits', {}))
            workers.append(record)
    calibrations = []
    spec = data[ORDINARY + 'CALIBRATION.json']
    for row in spec['actors']:
        item = copy.deepcopy(row)
        item['argv'][0] = transport['owned_image']['path']
        if row['id'] == diagnostic['calibration_id']:
            if row['expected_stderr'] != diagnostic['old_expected_stderr']:
                raise ValueError('manual diagnostic preimage changed')
            item['expected_stderr'] = diagnostic['expected_stderr']
        item.update(cwd=spec['cwd'], environment=spec['environment'], rc=row['expected_exit'],
                    stderr=item['expected_stderr'])
        if 'expected_snapshot' in row:
            item['stdout_json'] = row['expected_snapshot']
        else:
            item['stdout_exact'] = row['expected_stdout']
        calibrations.append(item)
    result = dict(status='Manual saved data from fixed equations/selection only; no reader/worker/probe output',
        inputs=PINS, substitution='Bind only expected request artifact/build_record and positive dependency requested artifact/record $VIVE_ROOT slots; calibration argv0 is the fixed owned transport path. Never normalize incoming replies or source/fact/case-root labels',
        workers=workers, calibrations=calibrations)
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')


if __name__ == '__main__':
    main()
