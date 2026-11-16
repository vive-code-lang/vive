"""Authored per-file token screen; no agent-task or static-parity claim."""
import argparse,importlib.util,json,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output',type=Path,required=True)
parser.add_argument('--revision',required=True)
args=parser.parse_args()
revision=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
if revision!=subprocess.check_output(['git','rev-parse',args.revision],cwd=ROOT,text=True).strip():
 raise SystemExit('HEAD differs')
guarded=[HERE/'sources.py',HERE/'controls',ROOT/'surface/tests/modules/public-owning-contracts/sources.py',ROOT/'surface/authoring/consuming-variants/fused-source.vive',ROOT/'surface/tests/resources/buffered-writer/uncertainty']
if subprocess.check_output(['git','status','--porcelain','--untracked-files=no','--',*map(str,guarded)],cwd=ROOT,text=True).strip():
 raise SystemExit('counted inputs are dirty')
spec=importlib.util.spec_from_file_location('factored_source',HERE/'sources.py');recipe=importlib.util.module_from_spec(spec);spec.loader.exec_module(recipe)
source=recipe.files();core={p.name:p.read_text() for p in sorted((HERE/'controls').glob('*.vive'))}
# Freeze accounting before execution: count every authored byte, including
# comments/formatting; sum each file independently without synthetic delimiters.
source_clients={k:['writer_contract.vive','writer_policy.vive',k+'_client.vive'] for k in ('retry','discard')}
core_clients={k:['core-library.vive','core-'+k+'.vive'] for k in ('retry','discard')}
common_paths=['surface/tests/resources/buffered-writer/uncertainty/'+n for n in ('provider.vive','writer_actor.h','writer_actor.c','host.c','check.py')]
common={name:(ROOT/name).read_text() for name in common_paths}
def collect(enc,files):return {name:len(enc.encode(text)) for name,text in files.items()}
import tiktoken
rows=[]
for encoding in ('cl100k_base','o200k_base'):
 enc=tiktoken.get_encoding(encoding);s,c,p=collect(enc,source),collect(enc,core),collect(enc,common)
 row=dict(encoding=encoding,Source_files=s,Core_files=c,common_files=p,Source_unique=sum(s.values()),Core_unique=sum(c.values()),common_provider=p[common_paths[0]],common_adapter_observer=sum(v for k,v in p.items() if k!=common_paths[0]))
 row['Source_cold_clients']={k:sum(s[n] for n in v) for k,v in source_clients.items()};row['Core_cold_clients']={k:sum(c[n] for n in v) for k,v in core_clients.items()}
 row['Source_uncached_total']=sum(row['Source_cold_clients'].values());row['Core_uncached_total']=sum(row['Core_cold_clients'].values())
 row['authored_ratio_Source_over_Core']=row['Source_unique']/row['Core_unique']
 # Disclose a conservative comment-only-line removal view for both layers;
 # it does not rewrite identifiers, whitespace in instructions or syntax.
 def without_comment_lines(files):
  return {k:''.join('\n' if line.lstrip().startswith(('#','//')) else line
                   for line in v.splitlines(keepends=True)) for k,v in files.items()}
 compact_s=collect(enc,without_comment_lines(source));compact_c=collect(enc,without_comment_lines(core))
 row['comment_line_removed_view']=dict(Source=sum(compact_s.values()),Core=sum(compact_c.values()),ratio_Source_over_Core=sum(compact_s.values())/sum(compact_c.values()),scope='Mechanical comment-only-line removal for both layers; all original maintained bytes also counted. Not a separately executed source treatment or static-parity qualification.')
 row['plus_provider_ratio']=(row['Source_unique']+row['common_provider'])/(row['Core_unique']+row['common_provider'])
 rows.append(row)
report=dict(status='counted-screen-only',revision=revision,tiktoken_version=tiktoken.__version__,accounting='Sum per-file authored tokens including comments and formatting. Unique shared files charged once; separate cold-client closures and repeated uncached sums. Provider and adapter/observer code disclosed equally. No generated Core/C counted as authored text.',scope='Finite behavior must qualify separately. Static refinements/module authority and ordinary edit parity are not established for manual Core. This is not full provider/query/context/teaching/edit/repair/failure accounting, minimum2x, native size or performance evidence.',rows=rows)
with args.output.open('x') as stream:stream.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],rows=[{k:r[k] for k in ('encoding','Source_unique','Core_unique','authored_ratio_Source_over_Core','plus_provider_ratio','comment_line_removed_view')} for r in rows]),indent=2))
