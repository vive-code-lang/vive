"""Isolated comparison. Only lower previously proposed source forms to ordinary checked Core."""
from pathlib import Path
import copy, importlib.util, json, os, re, shutil, subprocess as sp, sys
import tiktoken

W=Path(os.getenv('VIVE_STUDY_PATH',Path(__file__).resolve().parent)); ROOT=Path(os.getenv('VIVE_STUDY_REPO',Path(__file__).resolve().parents[5])); PORT=ROOT/'ports/ffmpeg'
PROPOSAL=PORT/'results/transcode/ergonomics/research'
def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


language = load_module("resource_sketch", PROPOSAL / "lower.py")
replay = load_module("transcode_oracle", PROPOSAL.parent / "replay.py")
COMPILER=os.getenv('VIVE_STUDY_COMPILER','a1b0682235cc38ab818062cecc247e7ddc0b7e1c')
toolkit=Path(os.getenv('VIVE_STUDY_BUILD',ROOT/'.research-cache/ffmpeg/releases'/COMPILER/'core/.lake/build'))
VIVE=toolkit/'bin/vive';NATIVE=toolkit/'bin/nativeC'
LEANC=os.getenv('VIVE_STUDY_LEAN','lean')
env={**os.environ,'LEAN_PATH':str(toolkit/'lib/lean')}
proc_re=re.compile(r'^(?:private )?proc \S+ .*?^end$',re.M|re.S)
MFLAGS=['-std=c11','-O3','-fPIC','-I',str(ROOT/'core/runtime')]
SAN=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']

def public(s):
 h=s.splitlines()[0]; name,sig=h.split(' in ',1); args,exits=sig.split(' ok ',1); y,n=exits.split(' err ',1)
 a=language.slots(args);live=[k for k,(_,v) in a.items() if not v]
 def expansion(x):return [] if x=='-' else live+x.split()[1:] if x.split()[0]=='=' else x.split()
 return name.split()[-1],a,expansion(y),expansion(n)

def apply_forms(src,bindings,projections,inline=False,additive=False):
 resources={ln.split()[1]:language.slots(' '.join(ln.split()[2:])) for ln in src.splitlines() if ln.startswith('resource ')}
 stats={'construct':[],'consume':[],'projection':[]}
 def change(m):
  body=m[0]; name,args,yes,no=public(body)
  if len(args)==1 and not name.startswith('_'):
   slot,(ty,vacant)=next(iter(args.items()))
   if ty in resources and len(resources[ty])==1 and next(iter(resources[ty].values()))==('word',False):
    ops=[ln.strip() for ln in body.splitlines()[1:-1]]
    if len(ops)==4 and ops[0].startswith('locals ') and ops[-1]=='return ok':
     local=ops[0][7:].removesuffix(':word')
     if vacant and yes==[slot] and not no and ops[2]==f'pack {slot} {local}':
      leaf=re.fullmatch(r'call (\w+) '+local+r' \?',ops[1])
      if leaf:
       stats['construct'].append(name)
       if bindings:return f'acquire {name} {slot}?:{ty} via {leaf[1]}'
     if not vacant and not yes and not no and ops[1]==f'unpack {slot} {local}':
      leaf=re.fullmatch(r'call (\w+) '+local+r' \?',ops[2])
      if leaf:
       stats['consume'].append(name)
       if bindings:return f'consume {name} {slot}:{ty} via {leaf[1]}'
  retained=[]
  for slot,(ty,vacant) in args.items():
   if vacant or slot not in yes or slot not in no or ty not in resources or len(resources[ty])!=1:continue
   field,(ft,_) = next(iter(resources[ty].items()))
   if ft!='word':continue
   get=re.search(r'^  unpack '+slot+r' (\w+)$',body,re.M)
   if not get:continue
   h=get[1]
   if body.count(f'  pack {slot} {h}\n')!=2:continue
   retained.append((slot,h,field))
   stats['projection'].append(name+'.'+slot)
  if (projections or inline) and retained:
   old=body
   if inline:
    body=re.sub(r'(^  locals .*)',r'\1 saved:word',body,count=1,flags=re.M)
   for slot,h,field in retained:
    body=body.replace(f'  pack {slot} {h}\n','')
    before=f'  unpack {slot} {h}'
    after=f'{before}\n  set saved {h}\n  pack {slot} saved' if inline else f'  field.word {h} {slot} {field}'
    body=body.replace(before,after)
   body=body.replace('failed:\n  return err','failed: return err')
   if body.endswith('failed: return err\nend'):
    body=body.replace(' else failed\n',' ?\n').replace('\nfailed: return err\nend','\nend')
   if inline and len(tiktoken.get_encoding('o200k_base').encode(body))>=len(tiktoken.get_encoding('o200k_base').encode(old)):
    body=old
  if additive:
   def exits(m):
    live=[key for key,(_,vacant) in args.items() if not vacant]
    words=m[2].split()
    if not live or words[0]=='=' or words[:len(live)]!=live:return m[0]
    ab=' '.join(['=',*words[len(live):]])
    return m[1]+ab if len(tiktoken.get_encoding('o200k_base').encode(' '+ab))<len(tiktoken.get_encoding('o200k_base').encode(' '+m[2])) else m[0]
   head,*lines=body.splitlines();head=re.sub(r'( ok )([^\n]+?)(?= err )|( err )(.+)$',lambda m:m[0],head)
   a,rest=head.split(' ok ',1);x,y=rest.split(' err ',1)
   def small(text):
    live=[k for k,(_,v) in args.items() if not v];words=text.split()
    if not live or words[:len(live)]!=live:return text
    shorter=' '.join(['=',*words[len(live):]])
    enc=tiktoken.get_encoding('o200k_base')
    return shorter if len(enc.encode(' '+shorter))<len(enc.encode(' '+text)) else text
   body='\n'.join([a+' ok '+small(x)+' err '+small(y),*lines])
  return body
 return proc_re.sub(change,src),stats

def count(text):
 return dict(bytes=len(text.encode()),**{k:len(tiktoken.get_encoding(k).encode(text)) for k in ('o200k_base','cl100k_base')})

def checked(tool,*args):
 return sp.check_output([tool,*args],env=env)

def compile_grade(d,mod,exe):
 source=d/'driver.vive'; file=d/(mod+'.vive')
 checked(VIVE,'check',source)
 code=checked(NATIVE,'export',source,exe,'vive_'+exe,'--trust-foreign-module',file)
 denied=sp.run([NATIVE,'export',source,exe,'vive_'+exe],capture_output=True,env=env)
 assert denied.returncode==1 and not denied.stdout and b'requires host trust' in denied.stderr
 nom=checked(LEANC,'--run',replay.interface_probe(ROOT,d),source);(d/'interfaces.txt').write_bytes(nom)
 (d/'driver.c').write_bytes(code)
 tmp=W/'object-input.c';tmp.write_bytes(code)
 out={}
 for t,flags in [('normal',[]),('sanitized',SAN)]:
  obj=d/(t+'.o'); sp.run(['cc',*MFLAGS,*flags,'-c',tmp,'-o',obj],check=True)
  symbols=sp.check_output(['nm','-u',obj],text=True)
  out[t]=dict(bytes=obj.stat().st_size,native_leaves=sum('_vm_' in l or '_vt_' in l for l in symbols.splitlines()),
               allocator_imports=[l.strip() for l in symbols.splitlines() if re.search(r'\b_(malloc|calloc|realloc|free)$',l)])
  assert not out[t]['allocator_imports']
 return out

def grade_custody(program,d,name):
 script=W/program/'base/custody_check.py'
 spec=importlib.util.spec_from_file_location('probe_'+program+'_'+name,script);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 if program=='transcode':
  m.MEDIA=d/'media.vive';m.ROOT=ROOT;result=m.main(VIVE)
 else:
  m.HERE=d;result=m.check(VIVE.parent)
 (d/'custody.json').write_text(json.dumps(result,indent=2)+'\n')
 return result

def evaluate(program,stem,entry):
 root=W/program;st=(root/'base'/(stem+'.vive')).read_text()
 driver=(root/'base/driver.vive').read_text();records={};captured={}
 for name,opts in [('base',(False,False,False,False)),('ordinary',(False,False,False,True)),
                  ('inline',(False,False,True,True)),('bindings',(True,False,False,False)),
                  ('projection',(False,True,False,False)),('both',(True,True,False,False))]:
  d=root/name;d.mkdir(exist_ok=True)
  authored,stats=apply_forms(st,*opts); expanded=language.lower(authored)
  (d/'authored.vive').write_text(authored)
  (d/(stem+'.vive')).write_text(expanded);(d/'driver.vive').write_text(driver)
  c=compile_grade(d,stem,entry);grade=grade_custody(program,d,name)
  res={'boundary':count(authored),'loop':count(driver),'C_bytes':(d/'driver.c').stat().st_size,'objects':c}
  if program=='remux':
   res['custody']={'refusals':len(grade['rejected']),'checked_driver':grade['driver'],'other_report_keys':list(grade)}
  else:res['custody']={key:val['status'] for key,val in grade['cases'].items()}
  res['complete']={k:res['boundary'][k]+res['loop'][k] for k in res['boundary']}
  for tag,filename in [('C_eq','driver.c'),('normal_eq','normal.o'),('sanitized_eq','sanitized.o'),('interfaces_eq','interfaces.txt')]:
   res[tag]=(d/filename).read_bytes()==(root/'base'/filename).read_bytes()
  assert res['interfaces_eq'] and all(i['native_leaves']==len(re.findall(r'^private foreign trusted nounwind proc ',st,re.M)) for i in c.values())
  if name=='bindings':assert res['C_eq'] and res['sanitized_eq']
  assert res['normal_eq']
  records[name]=res;captured={'construct':stats['construct'],'consume':stats['consume'],'projection':stats['projection']}
  print(program,name,res['boundary'],res['C_eq'],res['normal_eq'],res['sanitized_eq'],flush=True)
 return dict(patterns=captured,variants=records)

if __name__=='__main__':
 out={}
 for name,stem,entry in [('remux','mux','remux'),('transcode','media','transcode')]:
  out[name]=evaluate(name,stem,entry)
 (W/'paired.json').write_text(json.dumps(out,indent=2)+'\n')
