"""Generate mixed C consumers with the supplied private compiler and run the direct AV1 record."""
import json
import os
from pathlib import Path
import subprocess
import sys

def qualify(compiler, runtime, fixture, sequence, out):
    out.mkdir(parents=True, exist_ok=True)
    commands=[]
    def run(argv, want=0):
        command=list(map(str,argv))
        proc=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        commands.append(dict(argv=command,status=proc.returncode,output=proc.stdout.decode()))
        if proc.returncode!=want:
            raise RuntimeError((command,proc.returncode,proc.stdout.decode()[-3000:]))
        return proc.stdout
    run([compiler,'export-many',sequence,out,'av1_config_record','vive_direct_pointer','av1_config_record',
         'vive_direct_value','--inline-private','--value-root','vive_direct_value'])
    assert (out/'vive_direct_value.h').exists() and not (out/'vive_direct_pointer.h').exists()
    local=[compiler,'export-local','--host-prototypes',fixture,'three','vive_local_three','three','vive_local_three_ptr',
           '--inline-private','--value-root','vive_local_three','--from',sequence,'av1_config_record','vive_local_record',
           'av1_config_record','vive_local_record_ptr','--value-root','vive_local_record']
    (out/'embedded.h').write_bytes(run(local))
    bad=local.copy()
    bad[bad.index('--value-root')+1]='vive_local_record'
    refused=run(bad,want=1)
    assert b"unknown value export symbol 'vive_local_record'" in refused
    client=Path(__file__).with_name('client.c')
    cc=os.environ.get('CC','clang-18')
    rows=[]
    for label,flags in (('O0',['-O0']),('O2',['-O2']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])):
        tool=out/label
        run([cc,'-std=c11',*flags,'-I',runtime,'-I',out,client,out/'vive_direct_pointer.c',out/'vive_direct_value.c','-o',tool])
        result=run([tool]).decode().strip()
        rows.append(dict(build=label,output=result))
    symbols=run(['nm','--defined-only',out/'O0']).decode().splitlines()
    ordinary=[x.split()[-1] for x in symbols if '_vive_local_record_p_' in x]
    inline=[x.split()[-1] for x in symbols if '_vive_local_three_p_' in x]
    assert ordinary and not inline,(ordinary,inline)
    reused=out/'regeneration'
    generate=[compiler,'export-many',fixture,reused,'three','vive_join']
    run([*generate,'--value-root','vive_join'])
    header=reused/'vive_join.h'
    assert header.is_file()
    run(generate)
    assert not header.exists()
    declaration='#include <stdint.h>\n#include <stdbool.h>\nbool vive_join(uint64_t, uint64_t *, uint64_t *, uint64_t *);\n'
    header.write_text(declaration)
    run(generate)
    assert header.read_text()==declaration
    run([cc,'-std=c11','-O2','-I',runtime,'-include',header,'-c',reused/'vive_join.c','-o',reused/'pointer.o'])
    report=dict(runs=rows,records_per_host=9,record_procedures=4,word_edge_cases=5,
                scoped_unknown_symbol=refused.decode().strip(),ordinary_private_symbols=ordinary,forced_private_symbols=inline,
                value_header_removed=True,handwritten_header_compiled=True)
    (out/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
    (out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)
    return report

if __name__=='__main__':
    qualify(*map(Path,sys.argv[1:]))
