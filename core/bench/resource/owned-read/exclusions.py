import json
from pathlib import Path
import subprocess
from replay import BIN, HERE, WORK

def check(path, code):
    path.write_text(code)
    return subprocess.run([BIN/'vive','check',path],text=True,capture_output=True)

def one(s, old, new):
    if s.count(old)!=1: raise ValueError(old)
    return s.replace(old,new)

def main():
    d=WORK/'negative'
    d.mkdir(exist_ok=True)
    protocol=(HERE/'protocol.vive').read_text()
    client=(HERE/'harness.vive.inc').read_text()
    rows=[]
    def case(name, good, bad, expected):
        p=d/(name+'.vive')
        g=check(p,good)
        assert g.returncode==0, (name,'control',g.stderr)
        b=check(p,bad)
        rows.append({'name':name,'control':g.stdout.strip(),'status':b.returncode,'diagnostic':b.stderr.strip()})
        (WORK/'exclusions.json').write_text(json.dumps(rows,indent=2)+'\n')
        assert b.returncode==1 and expected in b.stderr,(name,expected,b.stderr)
    controls=[
        ('data-before-target','  eq mode 4 -> duplicate maybe_observe','  set changed 77\n  buffer.exchange data 0 changed else final_target\n  eq mode 4 -> duplicate maybe_observe',"\x27data\x27 is not definitely live"),
        ('late-ack-as-settled','  set changed 77','  call recycle slot late ready -> reusable answer\n  set changed 77','expected'),
        ('fault-with-pending','  call stop_observing slot after -> resumed resumed','  fault','no implicit disposer'),
        ('settle-twice','  set changed 77','  call cancel slot op both else first_target\n  set changed 77',"\x27op\x27 is not definitely live"),
    ]
    for name,old,new,error in controls:
        case(name,protocol+client,protocol+one(client,old,new),error)
    lose='''
proc abandon in slot:slice<word> late:LateAck@slot ok slot late err slot late
  return ok
end
'''
    bad=one(one(lose,'ok slot late err slot late','ok slot err slot late'),'  return ok','  drop late\n  return ok')
    case('drop-unsettled',protocol+lose,protocol+bad,'no implicit disposer')
    cross='''
proc relay in left:slice<word> right:slice<word> op:Read<Submitted>@left tag:Receipt<Target>@left value:word data?:buffer<word> done?:Settled@left ok left right value data done err left right op value
  call target_alone left op tag value data done else refused
  return ok
refused:
  return err
end
'''
    case('cross-reactor',protocol+cross,protocol+one(cross,'tag:Receipt<Target>@left','tag:Receipt<Target>@right'),'belongs to a different view')
    # Both slices have the same start, end, and physical owner.
    sibling='''
proc siblings in out?:word ok out err -
  locals home:buffer<word> a:slice<word> b:slice<word> data:buffer<word> one:word ready:Ready@a op:Read<Submitted>@a tag:Receipt<Target>@a done:Settled@a
  buffer.init home 0 ?
  slice.open a home 0 0 else no_a
  slice.open b home 0 0 else no_b
  buffer.init data 1 else no_data
  set one 1
  buffer.put data one else bad_one
  set one 1
issue:
  call fixture_ready a one ready else issue
offer:
  call submit a ready data one op else offer
target:
  call decode_target a one tag else target
  call target_alone a op tag one data done else target
  call recycle a done ready -> close finish
close:
  call close_ready a ready -> finish finish
finish:
  buffer.take data out else bad
  drop data
  drop b
  drop a
  drop home
  return ok
bad_one:
  drop one
bad:
  drop data
no_data:
  drop b
no_b:
  drop a
no_a:
  drop home
  return err
end
'''
    bad_sibling=one(one(sibling,'tag:Receipt<Target>@a','tag:Receipt<Target>@b'),'call decode_target a one tag','call decode_target b one tag')
    case('same-empty-sibling',protocol+sibling,protocol+bad_sibling,'belongs to a different view')
    (d/'protocol.vive').write_text(protocol)
    client_good="""import "protocol.vive" (Ready, close_ready)
proc retire in slot:slice<word> ready:Ready@slot ok slot err slot
  call close_ready slot ready -> done done
done:
  return ok
end
"""
    forge="""import "protocol.vive" (Permit, Ready)
proc forge in slot:slice<word> p:Permit ready?:Ready@slot ok slot ready err slot p
  pack ready p
  return ok
end
"""
    case('private-construction',client_good,forge,'private to its module')
    external=client_good.replace('close_ready','fixture_ready')
    case('private-issuer',client_good,external,"does not export 'fixture_ready'")
    for kind in ('target','ack'):
        raw = f"""import "protocol.vive" (Receipt, {kind.title()}, decode_{kind})
proc forge_receipt in slot:slice<word> generation:word tag?:Receipt<{kind.title()}>@slot ok = tag err =
  call decode_{kind} slot generation tag else refused
  return ok
refused:
  return err
end
"""
        case('private-'+kind+'-decoder',client_good,raw,f"does not export 'decode_{kind}'")
    print('paired checker controls/negatives:',len(rows))
if __name__=='__main__':
    main()
