/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "codec.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static bool read_all(const char *name,uint8_t **data,size_t *size)
{
    FILE *file=!strcmp(name,"-") ? stdin : fopen(name,"rb");
    if(!file) return false;
    uint8_t buf[32768];size_t cap=0,n;
    bool ok=true;
    while((n=fread(buf,1,sizeof buf,file))) {
        if(n>SIZE_MAX-*size) { ok=false;break; }
        size_t needed=*size+n;
        if(needed>cap) {
            cap=cap<=SIZE_MAX/2 && cap*2>=needed ? cap*2 : needed;
            uint8_t *more=realloc(*data,cap);
            if(!more) { ok=false;break; }
            *data=more;
        }
        memcpy(*data+*size,buf,n);*size=needed;
    }
    if(ferror(file)) ok=false;
    if(file!=stdin && fclose(file)) ok=false;
    return ok;
}

static bool aliases(const char *src,const char *dst)
{
    struct stat a,b;
    if(!strcmp(src,"-") || !strcmp(dst,"-")) return false;
    return !stat(src,&a) && !stat(dst,&b) && a.st_dev==b.st_dev && a.st_ino==b.st_ino;
}

int main(int argc,char **argv)
{
    if(argc!=5 || (strcmp(argv[1],"decode") && strcmp(argv[1],"info")) ||
       (strcmp(argv[2],"raw") && strcmp(argv[2],"webp") && strcmp(argv[2],"ivf"))) {
        fputs("usage: vive-vp8 decode|info raw|webp|ivf INPUT OUTPUT\n",stderr);return 2;
    }
    bool webp=!strcmp(argv[2],"webp"),ivf=!strcmp(argv[2],"ivf"),info=!strcmp(argv[1],"info");
    uint8_t *src=NULL,*out=NULL;size_t size=0;
    uint64_t offset=0,n=0,ap=0,an=0,key,ver,show,w,h,control,part;
    bool ok=!aliases(argv[3],argv[4]) && read_all(argv[3],&src,&size);
    if(ok && ivf) ok=vp8_ivf_output(src,size,info,&out,&n);
    else if(ok && webp) ok=vive_vp8_webp_packet(src,size,&offset,&n,&ap,&an);
    else n=size;
    if(ok && !ivf) ok=n && vive_vp8_header(src+offset,(size_t)n,&key,&ver,&show,&w,&h,&control,&part);
    if(ok && !info && !ivf) {
        size_t needed=(size_t)(w*h+2*((w+1)/2)*((h+1)/2)+(an ? w*h : 0));
        out=key ? malloc(needed) : NULL;
        ok=out && (webp ? vp8_decode_webp : vp8_decode_key)(src,size,out,needed,&n);
    }
    if(ok) {
        FILE *dest=!strcmp(argv[4],"-") ? stdout : fopen(argv[4],"wb");
        ok=dest!=NULL;
        if(ok && info && !ivf) ok=fprintf(dest,"{\"width\":%"PRIu64",\"height\":%"PRIu64",\"key\":%"PRIu64",\"version\":%"PRIu64",\"show\":%"PRIu64",\"alpha\":%d}\n",
                                 w,h,key,ver,show,an!=0)>0;
        else if(ok) ok=fwrite(out,1,(size_t)n,dest)==n;
        if(dest && fclose(dest)) ok=false;
    }
    free(out);free(src);
    if(!ok) fputs("invalid or unsupported VP8 input, or media I/O failed\n",stderr);
    return ok ? 0 : 1;
}
