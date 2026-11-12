#!/usr/bin/env python3
"""Actual public Surface JSON/editor/Node replay against frozen wire contracts."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
FREEZE = '1428cc0a3a7b152c3618aada2f1e19b0e2f9a8af'
SOURCE = '482d812ae7f94df4fdbd1981d0cccb747816b4df'
NODE = r'''
const fs=require('fs'), crypto=require('crypto');
const v=JSON.parse(fs.readFileSync(0,'utf8'));
function check(x){
 if(typeof x==='number'&&!Number.isSafeInteger(x))throw Error('unsafe JSON Number');
 if(x&&typeof x==='object')for(const y of Object.values(x))check(y);
}
function sorted(x){
 if(Array.isArray(x))return x.map(sorted);
 if(x&&typeof x==='object')return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])]));
 return x;
}
check(v);
const mode=process.argv[2];
if(mode==='api'){
 if(v.domains.Word[1]!=='18446744073709551615'||BigInt(v.domains.Word[1])!==(1n<<64n)-1n)throw Error('word endpoint');
 const {fingerprint,...contract}=v;
 const hash=crypto.createHash('sha256').update(JSON.stringify(sorted(contract))).digest('hex');
 if(hash!==fingerprint||hash!=='4617bcd4ed7cfbde356cbee6ea326f8cb073074e40a6e9c2480ac1a6622ee9d0')throw Error('fingerprint');
}
if(mode==='context'){
 if(v.domains.Word[1]!=='18446744073709551615')throw Error('context word');
 if(v.entry==='narrow'&&(v.domains.Bridge[0]!=='9007199254740992'||v.domains.Bridge[1]!=='9223372036854775808'))throw Error('context bridge');
}
console.log(JSON.stringify({status:'passed exact JavaScript JSON',mode}));
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    require(not out.exists(), 'choose a fresh output; preserve earlier failures')
    out.mkdir(parents=True)
    report = dict(status='running', freeze=FREEZE, source=SOURCE, commands=[],
                  counts=dict(cli_inputs=0, javascript=0, edits=0, native_builds=0))
    owned = []
    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    def command(label, argv, *, input=None, expected=0):
        start = time.monotonic()
        p = subprocess.run(list(map(str, argv)), cwd=ROOT, input=input, text=True,
                           capture_output=True, timeout=120)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)),
            returncode=p.returncode, stdout=p.stdout, stderr=p.stderr,
            elapsed=time.monotonic()-start))
        save()
        require(p.returncode == expected, label+' exit differs: '+p.stderr)
        return p
    def git(revision, path):
        return command('frozen-'+path, ['git','show',revision+':'+path]).stdout
    def node(label, value, mode='plain'):
        command(label, [shutil.which('node'), out/'check.cjs', mode], input=value)
        report['counts']['javascript'] += 1
    try:
        report['head_start'] = command('head-start',['git','rev-parse','HEAD']).stdout.strip()
        packet = json.loads(git(FREEZE,'surface/tests/numeric/full-word/CASES.json'))
        (out/'CASES.json').write_text(json.dumps(packet,indent=2)+'\n')
        text = git(SOURCE,'surface/tests/numeric/full-word/candidate.vive')
        (out/'check.cjs').write_text(NODE)
        shutil.copyfile(__file__,out/'producer.py')
        for optimized in (False, True):
            mode = 'optimized' if optimized else 'normal'
            work = out/mode
            work.mkdir()
            source = work/'candidate.vive'
            source.write_text(text)
            prefix = [sys.executable, *(['-O'] if optimized else [])]
            cli = prefix+[ROOT/'surface/vive']
            api = command(mode+'-api',cli+['api',source,'--entry','identity']).stdout
            require(json.loads(api)==packet['api_identity_literal'],mode+' manual selected API')
            node(mode+'-api-js',api,'api')
            for entry in ('identity','inferred','narrow'):
                context = command(mode+'-context-'+entry,prefix+['-m','surface.tools.context',source,'--entry',entry,'--dependencies']).stdout
                data = json.loads(context)
                require(data['domains']==packet['context_contract'][entry]['domains'],mode+' context endpoints '+entry)
                node(mode+'-context-js-'+entry,context,'context')
            for row in packet['cli_identity']:
                expected = row['expected']
                p = command(mode+'-'+row['id'],cli+['run',source,'--entry','identity','--inputs',row['inputs_json']],expected=expected.get('exit',0))
                if 'diagnostic' in expected:
                    require(json.loads(p.stderr)['diagnostic']['code']==expected['diagnostic'],row['id']+' diagnostic')
                    node(mode+'-'+row['id']+'-js',p.stderr)
                else:
                    require(json.loads(p.stdout)==expected,row['id']+' manual result')
                    node(mode+'-'+row['id']+'-js',p.stdout)
                report['counts']['cli_inputs'] += 1
            inspect = command(mode+'-inspect',cli+['edit','inspect',source,'--entry','identity']).stdout
            before = json.loads(inspect)
            require(before['validation']=='surface-check-passed','editor precondition')
            node(mode+'-inspect-js',inspect)
            body = work/'body.txt'
            body.write_text('{'+packet['editor_contract']['replacement_body']+'}')
            applied = command(mode+'-apply',cli+['edit','apply',source,'--entry','identity','--expect',before['revision'],'--body-file',body]).stdout
            result = json.loads(applied)
            require(result['status']=='applied' and result['revision']!=before['revision'],'actual edit publication')
            require('return n + 0;' in source.read_text() and source.read_text()!=text,'physical edit missing')
            node(mode+'-apply-js',applied)
            report['counts']['edits'] += 1
            after = command(mode+'-api-after',cli+['api',source,'--entry','identity']).stdout
            require(json.loads(after)==packet['api_identity_literal'],'edited API drift')
            node(mode+'-api-after-js',after,'api')
            context = command(mode+'-context-after',prefix+['-m','surface.tools.context',source,'--entry','identity']).stdout
            node(mode+'-context-after-js',context,'context')
            mapping = work/'map.json'
            command(mode+'-map',cli+['emit-core',source,'--entry','identity','--inputs','["18446744073709551615"]','--output',work/'emitted.vive','--map',mapping])
            node(mode+'-map-js',mapping.read_text())
        binary = out/'core-observation.bin'
        owned.append(binary)
        p = command('build-core-protocol',[sys.executable,ROOT/'surface/vive','build',out/'normal/candidate.vive','--entry','identity','--inputs','["18446744073709551615"]','--output',binary])
        require(json.loads(p.stdout)['format']=='Core observation JSON executable','artifact protocol changed')
        report['counts']['native_builds'] += 1
        raw = json.loads(command('raw-core-protocol',[binary]).stdout)
        require(raw['status']=='ok' and [r['word'] for r in raw['rows'] if r.get('word') is not None]==[18446744073709551615],'raw Core word differs')
        report['head_end'] = command('head-end',['git','rev-parse','HEAD']).stdout.strip()
        require(report['head_start']==report['head_end'],'qualification HEAD changed')
        report['status']='passed actual Surface tool JSON/editor/JavaScript'
    except BaseException as error:
        report.update(status='failed',error=str(error))
        raise
    finally:
        report['cleanup']={'logical_bytes':0,'removed':[]}
        for path in owned:
            if path.is_file():
                report['cleanup']['logical_bytes'] += path.stat().st_size
                report['cleanup']['removed'].append(str(path))
                path.unlink()
        save()
    print(json.dumps({k:report[k] for k in ('status','counts','cleanup')}))


if __name__=='__main__':
    main()
