"""Instantiate the same ring operation for words and a nondisposable owner."""
from pathlib import Path
import os

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

def make(directory, kind):
    template = (HERE/'trace.vive.in').read_text()
    source = template.replace('@CLIENT@', (HERE/(kind+'.vive.inc')).read_text())
    source = source.replace('@T@', 'word' if kind=='word' else 'Resident')
    output = directory/'trace.vive'
    output.write_text(source.replace('@LIB@', os.path.relpath(CORE/'std/owned_deque.vive',directory)))
    return output


DRIVER = '''#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_retained(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char** argv) {
    if(argc!=7)return 2;
    uint64_t x[6],h=0;
    for(int i=0;i<6;++i)x[i]=strtoull(argv[i+1],NULL,10);
    if(!vive_retained(x[0],x[1],x[2],x[3],x[4],x[5],&h))return 1;
    printf("%" PRIu64 "\\n",h);
}'''


def cases(n):
    return [('keep-all', (n,n,n//3,n,0,0)),('remove-all',(n,n,n//3,n,1,0)),
            ('alternating',(n,n,n//3,n,2,0)),('early-close',(n,n,n//3,n//4,2,0)),
            ('mutate',(n,n,n//3,n,2,1)),('replace',(n,n,n//3,n,2,2))]
def expected(case):
    _,n,front,limit,pred,mode=case
    mask=2**64-1;h=11
    ring=[*range(front-1,-1,-1),*range(front,n)];kept=[]
    for j,i in enumerate(ring):
        tag=i&3
        if j<limit:
            h=(33*h+tag)&mask
            if mode:tag^=1
            if not (True,False,tag%2==0,tag!=1)[pred]:continue
        kept.append((i,tag))
    h=(33*h+min(n,limit))&mask;h=(33*h+len(kept))&mask
    for i,tag in kept:
        h=(33*h+i)&mask;h=(33*h+tag)&mask
    return h
