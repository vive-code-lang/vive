/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "stream.h"
#include "webp.h"
#include <stdlib.h>
#include <string.h>

bool vive_webp_pack(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);

static bool frame(const uint8_t *packet,size_t length,const char *raw,struct ViveImageTarget *target,
                  uint8_t **out,uint64_t *size)
{
    uint64_t w,h,alpha,offset,payload;
    if(!vive_webp_info(packet,length,&w,&h,&alpha,&offset,&payload)) return false;
    if(!target->width) { target->width=w;target->height=h; }
    uint64_t layout=0;
    if(!raw || !strcmp(raw,"argb")) layout=2;
    else if(!strcmp(raw,"bgra")) layout=1;
    else if(!strcmp(raw,"abgr")) layout=3;
    else if(!strcmp(raw,"bgr24")) layout=5;
    bool native=layout==2 && w==target->width && h==target->height;
    size_t bytes=(size_t)(w*h*4);
    uint8_t *data=malloc(bytes);
    uint64_t n;
    if(!data) return false;
    bool ok=(native ? webp_decode_argb : webp_decode_rgba)(packet,length,data,bytes,&n);
    if(ok && !native) {
        ok=vive_render_image(&data,&n,w,h,"rgba",layout ? "rgba" : raw,*target);
        if(ok && layout) {
            size_t cap=layout==5 ? (size_t)(n-n/4) : (size_t)n;
            uint8_t *packed=malloc(cap);
            ok=packed && vive_webp_pack(data,(size_t)n,packed,cap,layout,&n);
            free(data);data=packed;
        }
    }
    if(!ok) { free(data);return false; }
    *out=data;*size=n;
    return true;
}

/* Validate produced frames before opening the user's destination. A stream
 * with more than one selected frame uses a temporary file for staged bytes. */
bool webp_stream_decode(const struct Input *in,const char *dest,bool overwrite,const char *raw,
                        uint64_t limit,struct ViveImageTarget target)
{
    size_t at=0;
    uint64_t count=0,n=0,packet=0;
    uint8_t *data=NULL;
    FILE *staged=NULL,*output=NULL;
    bool ok=false;
    if(!in->size || !vive_webp_packet_size(in->base,in->size,&packet)) goto finish;
    while(at<in->size && count<limit) {
        if(!vive_webp_packet_size(in->base+at,in->size-at,&packet) ||
           !frame(in->base+at,(size_t)packet,raw,&target,&data,&n)) goto finish;
        at+=(size_t)packet;
        ++count;
        if(!staged && at<in->size && count<limit) {
            staged=tmpfile();
            if(!staged) goto finish;
        }
        if(staged) {
            if(!write_bytes(staged,data,(size_t)n)) goto finish;
            free(data);data=NULL;
        }
    }
    if(staged && (fflush(staged) || fseek(staged,0,SEEK_SET))) goto finish;
    output=open_output(in->file,!strcmp(dest,"pipe:1") ? "-" : dest,overwrite);
    if(!output) goto finish;
    if(staged) {
        uint8_t block[32768];
        size_t got;
        while((got=fread(block,1,sizeof block,staged)))
            if(!write_bytes(output,block,got)) goto finish;
        ok=!ferror(staged);
    } else ok=write_bytes(output,data,(size_t)n);
finish:
    free(data);
    if(staged) fclose(staged);
    if(output && fclose(output)) ok=false;
    return ok;
}
