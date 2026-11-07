# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Bounded pure A-runtime classifiers. No process, compiler or campaign factory.

Reviewed scalar transport leaves derive from03912 runtime/data.py; fixed A
histories are supplied by Root's independent before-code observation packet.
"""
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path
import re

def need(value, message):
    if not value:
        raise ValueError(message)

def equal(a,b):
    if type(a) is not type(b):
        return False
    if isinstance(a,dict):
        return a.keys()==b.keys() and all(equal(a[k],b[k]) for k in a)
    if isinstance(a,(list,tuple)):
        return len(a)==len(b) and all(equal(x,y) for x,y in zip(a,b))
    return a==b

def same(a,b,message):
    need(equal(a,b),message)

def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def decode(raw, *, metadata=False):
    need(type(raw) in (str,bytes) and len(raw)<=32*1024*1024,'unbounded JSON input')
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'duplicate JSON key');result[key]=value
        return result
    def bad(value):
        raise ValueError('nonfinite/fractional observation number: '+value)
    def fractional(value):
        number=float(value)
        need(metadata and math.isfinite(number),'fractional observation number')
        return number
    return json.loads(raw,object_pairs_hook=pairs,parse_float=fractional,parse_constant=bad)

def pin(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{40}',value),'full Git pin required')
    return value

def word(value):
    need(type(value) is int and 0<=value<2**64,'not an unsigned word')
    return value

def native_arguments(row):
    p=row['provider'];bs=p['bytes']
    return [row['inputs'][0],0,0,*[int(p[k]) for k in ('open_refused','open_code','read_error_at','read_code','close_refused','close_code')],len(bs),*bs,*([0]*(3-len(bs)))]

def observation(kind,stdout,stderr,returncode,expected):
    need(type(returncode) is int and returncode==0 and stderr==b'','process failure is not a trap')
    if kind=='Reference':
        lines=stdout.splitlines();need(len(lines)==1,'Reference must emit one complete record')
        actual=decode(lines[0])
    else:
        need(kind=='native','unknown observation backend');actual=decode(stdout)
    same(actual,expected,'complete '+kind+' observation differs')
    return actual

def c_abi(text):
    found=re.findall(r'\bbool\s+vive_r2_entry\s*\(([^()]*)\)\s*\{',text)
    need(len(found)==1,'unique actual C export required')
    args=found[0].split(',');need(len(args)==3,'actual C arity')
    for n,arg in enumerate(args):
        arg=re.sub(r'\b(?:restrict|__restrict|__restrict__)\b','',arg).strip()
        need(re.fullmatch(r'uint64_t\s+\w+' if n==0 else r'uint64_t\s*\*\s*\w+',arg),'actual C type/order')

def project_import(text,original,target,provider,replacement):
    import os
    lines=text.splitlines(keepends=True);found=[]
    for n,line in enumerate(lines):
        match=re.fullmatch(r'import ([^\s]+\.vive)\n',line)
        if match:
            need((Path(original).parent/match[1]).resolve()==Path(provider),'unexpected import closure')
            found.append(n)
    need(len(found)==1,'expected exactly one provider import')
    n=found[0];old=lines[n]
    new='import '+os.path.relpath(replacement,Path(target).parent)+'\n'
    lines[n]=new;result=''.join(lines)
    restored=result.splitlines(keepends=True);restored[n]=old
    same(''.join(restored),text,'non-import projection changed bytes')
    return result,dict(line=n,before=old,after=new,original=str(original),target=str(target),provider=str(provider),replacement=str(replacement))


OBSERVATIONS_BLOB = '070a4dd0688bc4d2f5dad8067c653bb7f6a0f6dc'
EXPECTED_COUNTS = dict(check=62, snapshot=6, denial=12, export=4,
                       build=8, Reference=28, native=56)
HISTORY_PREFIXES = ['R%02d' % n for n in range(1, 11)] + ['N01', 'A01', 'A02', 'A03']
MODES = ('O0', 'O2')


class Receiver:
    def __init__(self, observations):
        same(blob(observations), OBSERVATIONS_BLOB, 'unknown independent A observations')
        packet = decode(observations)
        same(packet['schema'], 'proposed-contraction-runtime-expectations/1', 'observation schema')
        rows = packet['rows']
        same([r['id'].split('-')[0] for r in rows], HISTORY_PREFIXES, 'fixed14 history order')
        need(len({r['id'] for r in rows}) == 14, 'duplicate history')
        for row in rows:
            same([row['version'], row['entry']], ['intended', 'run'], 'unknown version/entry')
            same(row['edition'], 'wrapper9-neighbor' if row['id'].startswith('N01-') else 'main', 'history edition')
            same(row['expected_reference']['inputs'], row['inputs'], 'manual Reference input')
            same(row['expected_reference']['fault'], None, 'manual trap is not CoreFault')
            same(row['expected_native_REPORT']['outputs_before'], [91, 92, 93], 'manual sentinel')
        self._rows = {row['id']: deepcopy(row) for row in rows}

    def rows(self):
        return deepcopy(list(self._rows.values()))

    def row(self, identity):
        need(type(identity) is str and identity in self._rows, 'unknown fixed history')
        return deepcopy(self._rows[identity])

    def groups(self):
        groups = []
        for label, edition in (('A-main', 'main'), ('A-wrapper9', 'wrapper9-neighbor')):
            for style in ('inline', 'shared'):
                rows = [row for row in self.rows() if row['edition'] == edition]
                groups.append(dict(id=label + '-' + style, source_label=label, edition=edition,
                                   style=style, entry='surface_export', rows=rows))
        same([len(group['rows']) for group in groups], [13, 13, 1, 1], 'four artifact history counts')
        return groups

    def receive(self, kind, history, *, stdout, stderr, returncode):
        need(type(stdout) is bytes and stdout.endswith(b'\n') and stdout.count(b'\n') == 1,
             'observation must be one complete LF record')
        row = self.row(history)
        key = 'expected_reference' if kind == 'Reference' else 'expected_native_REPORT'
        return observation(kind, stdout, stderr, returncode, row[key])


def actor_plan(groups):
    """Register the fixed176 metadata actors; never execute or infer an answer."""
    same([group['id'] for group in groups],
         ['A-main-inline', 'A-main-shared', 'A-wrapper9-inline', 'A-wrapper9-shared'], 'artifact order')
    plan = []
    def add(label, kind, **fields):
        plan.append(dict(label=label, kind=kind, **fields))
    add('provider-initial-check', 'check')
    add('provider-initial-snapshot', 'snapshot')
    for group in groups:
        name = group['id']
        add(name + '-check', 'check', group=name)
        add(name + '-snapshot', 'snapshot', group=name)
        for number, row in enumerate(group['rows'], 1):
            for suffix, kind in (('provider-check', 'check'), ('client-check', 'check'), ('observe', 'Reference')):
                add(name + '-Ref-' + str(number) + '-' + suffix, kind, group=name, row=number, history=row['id'])
        for cause in ('missing', 'Source', 'importer'):
            add(name + '-deny-' + cause, 'denial', group=name, cause=cause)
        add(name + '-export', 'export', group=name)
        for mode in MODES:
            add(name + '-' + mode + '-build', 'build', group=name, mode=mode)
            for number, row in enumerate(group['rows'], 1):
                add(name + '-' + mode + '-' + str(number), 'native', group=name,
                    mode=mode, row=number, history=row['id'])
    add('provider-final-check', 'check')
    add('provider-final-snapshot', 'snapshot')
    same(len(plan), 176, 'complete176 actor bound')
    same(len({row['label'] for row in plan}), 176, 'actor labels must be distinct')
    same({kind: sum(row['kind'] == kind for row in plan) for kind in EXPECTED_COUNTS},
         EXPECTED_COUNTS, '176 actor kinds')
    return plan


def receive_snapshot(stdout, *, returncode, stderr, entry, sources, interface):
    need(type(returncode) is int and returncode == 0 and stderr == b'', 'snapshot process failure')
    expected = dict(version=1, entry=str(entry), sources=sources, interface=interface)
    value = decode(stdout)
    same(value, expected, 'complete ordered snapshot/interface differs')
    return value


def receive_denial(*, returncode, stdout, stderr, entry, declaring_provider):
    need(type(returncode) is int and returncode == 1 and stdout == b''
         and type(stderr) is bytes,
         'grant denied for a different cause')
    entry, provider = str(entry), str(declaring_provider)
    need(all(Path(value).is_absolute() and not any(c in value for c in "'\r\n")
             for value in (entry, provider)), 'grant denial requires canonical selected path literals')
    expected = (re.escape(entry.encode()) + rb": foreign symbol '[^'\r\n]+' requires host trust for declaring module '"
                + re.escape(provider.encode()) + rb"'\n")
    need(re.fullmatch(expected, stderr) is not None, 'grant denied for a different cause or declaring provider')


def validate_c_export(raw):
    need(type(raw) is bytes, 'C output must preserve raw bytes')
    text = raw.decode('utf-8')
    c_abi(text)
    # Every explicit prototype of this symbol must match its definition too.
    for args in re.findall(r'\bbool\s+vive_r2_entry\s*\(([^()]*)\)\s*;', text):
        c_abi('bool vive_r2_entry(' + args + ') {')
    return text


def source_interface(text, provider, style):
    """Full public interface: one generated scalar export plus exact provider."""
    lines=[line for line in text.splitlines() if re.match(r'^proc surface_export in ',line)]
    need(len(lines)==1,'missing public Source Core header')
    header=lines[0].split(' in ',1)[1].split(' ok ',1)[0]
    pieces=re.findall(r'(?:(val)\s+)?([A-Za-z_][A-Za-z_0-9]*)(\?)?:word',header)
    need(len(pieces)==3,'non-word Source public header')
    formals=[]
    for n,(marked,name,optional) in enumerate(pieces):
        same(bool(optional),n>0,'unexpected Source optional/input order')
        row=dict(name=name,ty={'kind':'word'},entry=n==0,ok=True,err=n==0,loanFrom=None)
        if marked:row['valueInput']=True
        same(bool(marked),style=='inline' and n==0,'style-dependent Source val convention')
        formals.append(row)
    need(len({f['name'] for f in formals})==3,'duplicate C ABI formal')
    return dict(nominals=deepcopy(provider['nominals']),procedures=[dict(name='surface_export',params=[],keyParams=[],orderParams=[],formals=formals),*deepcopy(provider['procedures'])])
