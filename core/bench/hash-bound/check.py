"""Exercise one generic collection body with two nominal bindings against Rust."""
import argparse,itertools,json,os,re,subprocess
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
NO_DENIAL = 1_000_000
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import check_history
from core.tests.integration.reference_cases import Call


def run(args,data=None):
    p=subprocess.run(args,input=data,text=True,capture_output=True)
    if p.returncode:raise RuntimeError((list(map(str,args)),p.returncode,p.stdout[-500:],p.stderr[-1800:]))
    return p.stdout


def revision(core):
    root = core.resolve().parent
    if not (root / ".git").exists() and (root / "revision").is_file():
        return (root / "revision").read_text().strip()
    return run(["git", "-C", core, "rev-parse", "HEAD"]).strip()


def history_cases():
    return list(itertools.product((0,1,6,7,16,37,129),(17,23,2**64-1),(0,1,7,64),(0,1)))


def unobserved(source, target):
    """Omit native allocation markers while retaining the policy import and algorithm."""
    policies = os.path.relpath(HERE / "policies.vive", target.parent)
    program = source.read_text().replace('"policies.vive"', f'"{policies}"')
    for name, symbol, inputs in (("observe", "bound_marker", "phase:word opened:word"),
                                 ("mark", "policy_churn_marker", "phase:word")):
        frame = f"in {inputs} ok = err ="
        program = program.replace(f"extern c proc {name} = {symbol} {frame}",
                                  f"proc {name} {frame}\n  return ok\nend")
    target.write_text(program)
    return target


def check_histories(source, rows, issuer, out, *, denials=False):
    """Save the oracle rows and replay each with fresh allocation state."""
    def call(entry, *rest):
        *inputs, digest = rest
        deny = inputs.pop() if denials else NO_DENIAL
        return Call(entry, tuple(inputs), digest, fuel=3_500_000, deny=-1 if deny == NO_DENIAL else deny)
    count = check_history(issuer, source, out, ((row, call(*row)) for row in rows))
    return f"{count} bound histories"


def qualify(out,issuer):
    out.mkdir();src=HERE/'words.vive';tools=issuer/'.lake/build/bin';cc=os.environ['CC'];rust=os.environ['RUSTC']
    version=run([rust,'--version']).strip();assert version.startswith('rustc 1.88.0 ')
    stock=out/'stock';run([rust,'--edition=2021','-Copt-level=3','-Ctarget-cpu=x86-64-v3',HERE/'stock.rs','-o',stock])
    cxx = os.environ.get('CXX', 'clang++')
    cpp_object = out/'cpp-stock.o'
    run([cxx, '-O3', '-march=x86-64-v3', '-std=c++20', '-c', HERE/'stock.cpp', '-o', cpp_object])
    cases=history_cases()
    tape=''.join(' '.join(map(str,row))+'\n' for row in cases);(out/'cases.tsv').write_text(tape)
    ref=[];indirect={}
    (out/'checked.stdout').write_text(run([tools/'vive','check',src]))
    for mode,entry in enumerate(('rotate_map','constant_map','rotate_set','constant_set')):
        unit=out/(entry+'.c');unit.write_text(run([tools/'nativeC','export',src,entry,'vive_history']))
        expected=run([stock],''.join(f'{mode} {line}\n' for line in tape.splitlines()));(out/(entry+'-rust.tsv')).write_text(expected)
        host, cpp = out/(entry+'-cpp-host.o'), out/(entry+'-cpp')
        run([cc, '-O3', '-march=x86-64-v3', '-std=c11', '-DPROFILE', '-DSTOCK_MODE='+str(mode),
             '-c', HERE/'history.c', '-o', host])
        run([cxx, host, cpp_object, '-o', cpp])
        actual = run([cpp], tape)
        assert actual == expected, entry
        (out/(entry+'-cpp.tsv')).write_text(actual)
        for flavor,opts in [('release',['-O3','-march=x86-64-v3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
            exe=out/(entry+'-'+flavor);flags=['-std=c11','-I',issuer/'runtime'];run([cc,*opts,*flags,unit,HERE/'history.c','-o',exe])
            values=run([exe],tape);assert values==expected,(entry,flavor);(out/(exe.name+'.tsv')).write_text(values)
            if flavor=='release':
                obj=out/(entry+'.o');run([cc,*opts,*flags,'-c',unit,'-o',obj]);asm=run(['objdump','-dr',obj]);(out/(entry+'.asm')).write_text(asm)
                indirect[entry]=len(re.findall(r'\bcallq?\s+\*',asm));assert indirect[entry]==0
        for row,gold in zip(cases,map(int,expected.split()),strict=True):
            n,seed,cap,reserve=row
            if n in (0,7) and seed in (17,2**64-1) and cap in (0,7): ref.append((entry,*row,gold))
    observed = check_histories(src, ref, issuer, out)
    # The losing builder is still live if its constructor is rejected.
    bad = out / "crossed.vive"
    policies = os.path.relpath(HERE / "policies.vive", out)
    bad.write_text(f"""import "{policies}" (ConstantBuilder, RotateBuilder)
import std.hash_policy (PolicyMap, policy_map_with_hasher)
proc crossed in incoming:RotateBuilder map?:PolicyMap<word,word,ConstantBuilder> ok map err incoming
  call policy_map_with_hasher<word,word,ConstantBuilder> incoming map ?
  return ok
end
""")
    v = subprocess.run([tools/'vive', 'check', bad], text=True, capture_output=True)
    assert v.returncode and re.search(r"expected \w*ConstantBuilder, found \w*RotateBuilder", v.stderr), v.stderr
    (out/'crossed.stderr').write_text(v.stderr)
    result=dict(source=revision(CORE),issuer=revision(issuer),tools={n:(tools/n).stat().st_size for n in ('vive','nativeC')},rust=version,cases=4*len(cases),reference=observed,indirect_calls=indirect,crossed=v.stderr.strip())
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path,required=True);p.add_argument('--issuer',type=Path,required=True)
    a=p.parse_args();qualify(a.out,a.issuer)
