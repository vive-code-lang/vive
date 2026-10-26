/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "aiff.h"
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_aiff_form(const uint8_t *, size_t, uint64_t *, uint64_t *);
bool vive_aiff_chunk(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aiff_comm(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
bool vive_aiff_version(const uint8_t *, size_t, uint64_t *);
bool vive_aiff_channel(const uint8_t *, size_t, uint64_t *);
bool vive_aiff_sound(const uint8_t *, size_t, uint64_t, uint64_t *, uint64_t *);
bool vive_aiff_extent(uint64_t, uint64_t, uint64_t, uint64_t *);
bool vive_aiff_packet(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aiff_pcm(uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
bool vive_aiff_metadata(uint8_t *, size_t, uint64_t, const uint8_t *, size_t, uint64_t *);
bool vive_aiff_header(uint8_t *, size_t, const uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);

void aiff_clear(struct AiffInfo *info)
{
    for (size_t i=0; i<4; ++i) free(info->text[i]);
    *info=(struct AiffInfo){0};
}

static bool discard(FILE *f, uint64_t bytes)
{
    uint8_t buf[8192];
    while (bytes) {
        size_t n=bytes < sizeof buf ? (size_t)bytes : sizeof buf;
        if (fread(buf,1,n,f)!=n) return false;
        bytes-=n;
    }
    return true;
}

static const char *deliver(FILE *input, struct AiffInfo *s, AiffPacket *packet, void *ctx)
{
    uint8_t buf[4096];
    uint64_t duration;
    if (!vive_aiff_extent(s->data_size,s->align,s->frames,&duration)) return "COMM frame count and SSND size disagree";
    for (uint64_t offset=0; offset<s->data_size;) {
        uint64_t bytes, pts, duration;
        if (!vive_aiff_packet(s->data_size,offset,s->align,&bytes,&pts,&duration)) return "invalid PCM packet";
        if (fread(buf,1,(size_t)bytes,input)!=bytes) return "truncated SSND packet";
        if (packet && !packet(ctx,s,buf,(size_t)bytes,s->data_start+offset,pts,duration)) return "packet sink refused";
        offset+=bytes;
    }
    return NULL;
}

const char *aiff_demux(FILE *input, struct AiffInfo *info, AiffPacket *packet, void *ctx)
{
    uint8_t header[23];
    uint64_t left, form_size, unused;
    bool sound=false, deferred=false, version=false;
    bool seekable=ftello(input)>=0;
    if (fread(header,1,12,input)!=12 || !vive_aiff_form(header,12,&info->kind,&left)) return "invalid FORM AIFF/AIFC";
    form_size=left+12;
    while (left) {
        uint64_t action,size,pad,next;
        if (fread(header,1,8,input)!=8 || !vive_aiff_chunk(header,8,left,&action,&size,&pad,&next))
            return "truncated or invalid FORM chunk";
        uint64_t body_at=form_size-left+8;
        if (sound && !seekable) {
            if (!discard(input,size)) return "truncated trailing chunk";
        } else if (action==1) {
            size_t n=size<sizeof header ? (size_t)size : sizeof header;
            if (info->codec || fread(header,1,n,input)!=n ||
                !vive_aiff_comm(header,n,info->kind,size,&info->codec,&info->channels,&info->rate,&info->frames,&info->tag) ||
                !vive_aiff_pcm(info->codec,info->channels,&info->bits,&info->align,&unused))
                return "invalid or unsupported COMM";
            if (!discard(input,size-n)) return "truncated COMM";
        } else if (action==2) {
            uint64_t offset;
            if (sound || size<8 || fread(header,1,8,input)!=8 ||
                !vive_aiff_sound(header,8,size,&offset,&info->data_size) || !discard(input,offset)) return "invalid SSND";
            info->data_start=body_at+8+offset;
            sound=true;
            if (info->codec) {
                const char *error=deliver(input,info,packet,ctx);
                if (error) return error;
            } else {
                if (!seekable || !discard(input,info->data_size)) return "SSND before COMM requires a seekable input";
                deferred=true;
            }
        } else if (action==3) {
            if (version || size!=4 || fread(header,1,4,input)!=4 || !vive_aiff_version(header,4,&unused)) return "invalid FVER";
            version=true;
        } else if (action==4) {
            if (info->layout_channels || size!=12 || fread(header,1,12,input)!=12 || !vive_aiff_channel(header,12,&info->layout_channels))
                return "unsupported CHAN layout";
        } else if (action>=5) {
            if (size>=SIZE_MAX) return "text chunk too large";
            char *value=malloc((size_t)size+1);
            if (!value) return "cannot allocate text chunk";
            if (fread(value,1,(size_t)size,input)!=size) { free(value); return "truncated text chunk"; }
            value[size]=0;
            free(info->text[action-5]);
            info->text[action-5]=value;
        } else if (!discard(input,size)) return "truncated ancillary chunk";
        if (!discard(input,pad)) return "truncated chunk pad";
        left=next;
    }
    if (!sound || !info->codec || (info->layout_channels && info->layout_channels!=info->channels))
        return "missing sound/format or conflicting channel layout";
    if (deferred) {
        off_t end=ftello(input);
        if (end<0 || fseeko(input,end-(off_t)(form_size-info->data_start),SEEK_SET)) return "cannot seek to sound";
        const char *error=deliver(input,info,packet,ctx);
        if (error) return error;
        if (fseeko(input,end,SEEK_SET)) return "cannot restore FORM end";
    }
    return NULL;
}

static const char *pump(FILE *src, FILE *dest, bool streaming, uint64_t *total)
{
    uint8_t buf[32768];
    size_t n;
    *total=0;
    while ((n=fread(buf,1,streaming ? 4096 : sizeof buf,src))!=0) {
        if (*total>UINT32_MAX-n) return "payload exceeds AIFF's 32-bit size";
        if (fwrite(buf,1,n,dest)!=n || (streaming && fflush(dest))) return "cannot write PCM";
        *total+=n;
    }
    return ferror(src) ? "cannot read PCM" : NULL;
}

const char *aiff_mux(FILE *raw, FILE *dest, enum AiffMode mode, uint64_t codec, uint64_t channels,
                     uint64_t rate, uint64_t preferred_tag, uint64_t source_layout, const char *const text[4])
{
    size_t cap=128;
    for (size_t i=0; i<4; ++i) {
        if (!text[i]) continue;
        size_t len=strlen(text[i]);
        if (len>UINT32_MAX-9 || cap>UINT32_MAX-9-len) return "metadata too large";
        cap+=len+9;
    }
    uint8_t *header=malloc(cap), *tags=malloc(cap);
    FILE *spool=NULL;
    const char *error=NULL;
    uint64_t tag_bytes=0, header_size, data_size=0;
    if (!header || !tags) { error="cannot allocate AIFF header"; goto done; }
    for (size_t i=0; i<4; ++i) {
        uint64_t n;
        if (!text[i]) continue;
        if (!vive_aiff_metadata(tags+tag_bytes,cap-(size_t)tag_bytes,i,(const uint8_t *)text[i],strlen(text[i]),&n))
            { error="invalid AIFF metadata"; goto done; }
        tag_bytes+=n;
    }
    off_t start=0;
    if (mode==AIFF_SEEKABLE && (start=ftello(dest))<0) { error="cannot locate output header"; goto done; }
    bool known=mode==AIFF_FINITE_PIPE;
    if (known) {
        struct stat st;
        off_t pos=ftello(raw);
        if (pos>=0 && fstat(fileno(raw),&st)==0 && S_ISREG(st.st_mode) && st.st_size>=pos)
            data_size=(uint64_t)(st.st_size-pos);
        else {
            spool=tmpfile();
            if (!spool) { error="cannot allocate finite-output spool"; goto done; }
            error=pump(raw,spool,false,&data_size);
            if (error || fseeko(spool,0,SEEK_SET)) { if (!error) error="cannot rewind spool"; goto done; }
            raw=spool;
        }
    }
    if (!vive_aiff_header(header,cap,tags,tag_bytes,codec,channels,rate,preferred_tag,source_layout,data_size,known,&header_size))
        { error="invalid PCM format, extent or rate"; goto done; }
    if (fwrite(header,1,(size_t)header_size,dest)!=header_size || (mode==AIFF_STOCK_PIPE && fflush(dest))) { error="cannot write header"; goto done; }
    uint64_t delivered;
    error=pump(raw,dest,mode==AIFF_STOCK_PIPE,&delivered);
    if (error) goto done;
    if ((known && delivered!=data_size) ||
        !vive_aiff_header(header,cap,tags,tag_bytes,codec,channels,rate,preferred_tag,source_layout,delivered,1,&header_size))
        { error="incomplete PCM frame or AIFF size overflow"; goto done; }
    if ((delivered&1) && fputc(0,dest)==EOF) { error="cannot write SSND pad"; goto done; }
    if (mode==AIFF_SEEKABLE) {
        off_t end=ftello(dest);
        if (end<0 || fseeko(dest,start,SEEK_SET) ||
            fwrite(header,1,(size_t)header_size,dest)!=header_size || fseeko(dest,end,SEEK_SET))
            { error="cannot patch finite AIFF header"; goto done; }
    }
    if (fflush(dest)) error="cannot flush AIFF";
done:
    if (spool) fclose(spool);
    free(tags);
    free(header);
    return error;
}
