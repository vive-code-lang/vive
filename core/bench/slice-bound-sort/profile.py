"""Measure the checked half sort and complete caller separately with stock Rust controls."""
import argparse,json,os,re,subprocess
from pathlib import Path
from check_words import HERE,CORE,run


def profile(issuer,out):
    out.mkdir();src=HERE/'probe.vive';lines=[]
    for line in src.read_text().splitlines():
        if line.startswith('import '):line='import '+os.path.relpath(HERE/line[7:],out)
        lines.append(line)
    measured='\n'.join(lines).replace('private record Ascending', '''private foreign trusted nounwind proc begin c sort_clock_begin in point:word ok = err =
private foreign trusted nounwind proc finish c sort_clock_end in point:word ok = err =

private record Ascending''').replace('  split.call sort_half<P> vec cut policy which else failed', '''  call begin cut -> window window
window:
  split.call sort_half<P> vec cut policy which else failed_window
  call finish cut -> folded folded
failed_window:
  call finish cut -> failed failed
folded:''')
    probe=out/'timed.vive';probe.write_text(measured+'\n');cc=os.environ['CC'];rust=os.environ['RUSTC'];rows=[]
    for direction in ('ascending','descending'):
        key='words_'+direction;unit=out/(key+'.c');unit.write_text(run([issuer/'.lake/build/bin/nativeC','export',probe,key,'vive_sort_case','--trust-foreign-module',probe]))
        lib=out/(key+'.a');args=['--cfg','descending'] if direction=='descending' else []
        run([rust,'--edition=2021','--crate-type=staticlib','-Copt-level=3','-Ctarget-cpu=x86-64-v3','-Cpanic=abort','--cfg','sort_window',*args,HERE/'stock.rs','-o',lib]);flags=['-O3','-march=x86-64-v3','-std=c11','-DPROFILE','-I',issuer/'runtime']
        vive=out/(key+'-vive');stock=out/(key+'-rust');run([cc,*flags,unit,HERE/'word_host.c','-o',vive]);run([cc,*flags,HERE/'word_host.c',lib,'-ldl','-lm','-pthread','-o',stock])
        for n in (4096,65536):
            for shape in range(3):
                tape=f'{n} 0 1 {shape}\n'
                for window in ('whole','sort'):
                    row=dict(n=n,shape=shape,direction=direction,interval=window);seen=None
                    for role,exe in [('vive',vive),('rust',stock)]:
                        stem=f'{n}-{shape}-{direction}-{window}-{role}';cg=out/(stem+'.callgrind');env=os.environ.copy()
                        if window=='sort':env['VIVE_SORT_ONLY']='1'
                        p=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(cg),exe],env=env,input=tape,text=True,capture_output=True)
                        (out/(stem+'.stdin')).write_text(tape);(out/(stem+'.stderr')).write_text(p.stderr);(out/(stem+'.stdout')).write_text(p.stdout);p.check_returncode()
                        answer=tuple(map(int,p.stdout.split()));assert answer[0] and (seen is None or answer==seen);seen=answer
                        row[role]=int(re.search(r'^totals: (\d+)',cg.read_text(),re.M)[1])
                    row['result']=seen[1];rows.append(row);print(row,flush=True)
    result=dict(source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),metric='Callgrind guest instructions',rows=rows);(out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--issuer',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();profile(a.issuer,a.out)
