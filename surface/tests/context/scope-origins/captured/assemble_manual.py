"""Assemble manual saved data from frozen equations; never import the receiver."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath

HERE = 'surface/tests/context/scope-origins/captured/'
INPUTS = {
    'FACTS.json': 'ec3c19bb763735478d87ea6439c626f4cb8547bb',
    'ENVELOPE.json': '548f60fe0c84cd5818c506db495e1eb6c93f090f',
    'PROVIDER.json': '58cd334ea3f396f7c7cdb41bc7c680a9536f9071',
    'approval.json': '86beba47be8d0527f4b827c1cded92b6558d9323',
    'runtime-selection.json': 'e075bb250e9d4d690d1dba2461a3d4c7704c2039',
}


def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    data = {}
    for name, expected in INPUTS.items():
        raw = (args.root / HERE / name).read_bytes()
        if blob(raw) != expected:
            raise ValueError('manual input changed: ' + name)
        data[name] = json.loads(raw)
    facts, envelope, provider = data['FACTS.json'], data['ENVELOPE.json'], data['PROVIDER.json']
    approval, selected = data['approval.json'], data['runtime-selection.json']
    profile = dict(schema='vive-captured-profile/1', namespaces=approval['namespaces'],
        entrypoint=approval['entrypoint'], members=[dict(module=row['module'], path=row['logical'],
        package=row['package'], blob=row['blob']) for row in approval['members']])
    encoded_profile = json.dumps(profile, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
    installation = blob(encoded_profile)  # Expected identity data; no profile/bundle file or source encoding.
    records = []
    for fact in facts['records']:
        source = fact['source']
        source_path = source['canonical_entry'].replace('$CASE_ROOT', selected['case_root'])
        request = dict(schema=envelope['request']['schema'], source=source_path,
            provider=selected['case_root'] + '/providers/reader.vive',
            artifact='$VIVE_ROOT/' + selected['query']['artifact']['path'],
            build_record='$VIVE_ROOT/' + selected['query']['build_record']['path'],
            selection=fact['request_selection'])
        for mode in (0, 1):
            runtime = selected['runtimes'][str(mode)]
            slots = {
                '$EXTERNALLY_APPROVED_PROFILE_CANONICAL_GIT_BLOB': installation,
                '$ROOT_FROZEN_EXACT_VERSION_TRIPLE': runtime['version'], '$MODE_0_OR_1': mode,
                '$ROOT_FROZEN_COMPLETE_SYS_FLAGS_FOR_THIS_ARGV': runtime['flags'],
                '$ROOT_FROZEN_COMPLETE_XOPTIONS': runtime['xoptions'],
                '$ROOT_FROZEN_COMPLETE_ISOLATED_SYS_PATH': runtime['import_paths'],
                '$ROOT_FROZEN_COMPLETE_WARNOPTIONS': runtime['warnoptions'],
                '$ROOT_FROZEN_FILESYSTEM_ENCODING': runtime['filesystem_encoding'],
                '$EXACT_COMPLETE_LITERAL_CASE_FACTS': fact['expected_facts'],
                '$SUM_ALL_43_KNOWN_APPROVED_MEMBER_BYTES': 493257,
                '$EXACT_SORTED_43_MODULE_BLOB_PAIRS_FROM_EXTERNAL_APPROVAL':
                    [[row['module'], row['blob']] for row in approval['members']],
                '$CASE_SOURCE_REQUESTED': request['source'], '$CASE_SOURCE_CANONICAL': source_path,
                '$FROZEN_EDITION_BYTES': source['bytes'], '$FROZEN_EDITION_BLOB': source['blob'],
                '$CASE_ROOT/providers/reader.vive': request['provider'],
                '$PROVIDER_JSON_SOURCE_BYTES': provider['source']['bytes'],
                '$PROVIDER_JSON_SOURCE_BLOB': provider['source']['blob'],
                '$PROVIDER_JSON_CANONICAL_INTERFACE_BLOB': provider['interface_canonical_blob'],
                '$PROVIDER_JSON_CANONICAL_INTERFACE_BYTES': provider['interface_canonical_bytes'],
                '$ROOT_SELECTED_HISTORICAL_ELF': request['artifact'],
                '$ROOT_SELECTED_HISTORICAL_OWNER_RECORD': request['build_record'],
                '$EXACT_SENT_CASE_SELECTION': fact['request_selection'],
                '$CASE_SOURCE_CANONICAL_PARENT': str(PurePosixPath(source_path).parent),
                '$EXACT_CASE_LOGICAL_BASENAME': source['logical_parse_name'],
            }

            def bind(value):
                if type(value) is dict:
                    return {key: bind(child) for key, child in value.items()}
                if type(value) is list:
                    return [bind(child) for child in value]
                if type(value) is str and value.startswith('$'):
                    if value not in slots:
                        raise ValueError('unbound manual equation: ' + value)
                    return slots[value]
                return value

            records.append(dict(case_id=fact['id'], mode=mode, sent_request=request,
                                returncode=0, stderr='', reply=bind(envelope['success'])))
    result = dict(status='Manual saved data assembled only from frozen equations and Root selection; never receiver or worker output',
        runtime_selection_blob=INPUTS['runtime-selection.json'],
        substitution='Bind $VIVE_ROOT only in sent_request.artifact/build_record and dependencies.query.requested_artifact/requested_build_record before checks. No fact, source/case-root or actual wire normalization.',
        cases=records)
    args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
