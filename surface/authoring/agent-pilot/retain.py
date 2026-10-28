"""Publish model-visible text, usage and observations, without local build output."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def expand(record):
    def visit(value):
        if isinstance(value,dict):
            if set(value)=={'$ref'}: return visit(record['pool'][value['$ref']])
            return {key:visit(item) for key,item in value.items()}
        if isinstance(value,list): return [visit(item) for item in value]
        return value
    return visit(record['records'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cohort',type=Path)
    parser.add_argument('--qualification',type=Path)
    parser.add_argument('--replay',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--disposition',required=True)
    args = parser.parse_args()
    if args.replay:
        assert not args.cohort and not args.qualification
        raw = dict(replay=json.loads(args.replay.read_text()))
    else:
        assert args.cohort and args.qualification
        raw = dict(cohort=json.loads(args.cohort.read_text()),qualification=json.loads(args.qualification.read_text()))
    def normalize(value):
        if isinstance(value,dict):
            result = {key:normalize(item) for key,item in value.items() if key not in ('session_id','uuid')}
            if result.get('label')=='core-export' and result.get('exit_code')==0:
                result['stdout_bytes'] = len(value['stdout'].encode())
                result.pop('stdout')
                result['stdout_omitted'] = 'Successful generated C remains a local build artifact, never sent to the model.'
            return result
        if isinstance(value,list): return [normalize(item) for item in value]
        if isinstance(value,str):
            return value.replace(str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake'),'$LAKE').replace(str(ROOT/'.local/agent-pilot'),'$RUNS').replace(str(ROOT),'$VIVE_ROOT')
        return value
    normalized = normalize(raw)
    pool, seen = {}, {}
    def compress(value):
        if isinstance(value,dict): value = {k:compress(v) for k,v in value.items()}
        elif isinstance(value,list): value = [compress(v) for v in value]
        key = json.dumps(value,sort_keys=True,separators=(',',':'))
        if isinstance(value,(str,list,dict)) and len(key)>500:
            if key not in seen:
                reference = 'value-'+str(len(pool)); seen[key]=reference; pool[reference]=value
            return {'$ref':seen[key]}
        return value
    record = dict(schema_version=1,disposition=args.disposition,records=compress(normalized),pool=pool,
        provenance='Exact final model responses, visible messages, source, provider usage, diagnostics and independent observations retained. Successful generated C and provider session/UUID identifiers omitted; local path prefixes normalized. Original usage/counts retained; pooled values expand reversibly. This publication is not a new run.')
    assert expand(record)==normalized
    args.output.write_text(json.dumps(record,indent=2)+'\n')


if __name__=='__main__':
    main()
