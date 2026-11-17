/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observe the registered writer on complete and partially refused IndexTableSegments. */
#ifndef HAVE_AV_CONFIG_H
#define HAVE_AV_CONFIG_H 1
#endif
#include "libavformat/mxfenc.c"

static unsigned warnings,errors;
static void count_log(void *ctx,int level,const char *fmt,va_list ap)
{
    if (level==AV_LOG_WARNING && strstr(fmt,"missing frames")) warnings++;
    if (level==AV_LOG_ERROR) errors++;
}

static void probe(unsigned seed)
{
    AVFormatContext *s=NULL; uint8_t *out=NULL;
    const int set=seed%16, tracks=1+(seed/16)%5, reorder=(seed/80)&1;
    const int units[]={0,1,2,4,6,16,126,127,128,129,130,131,4,7,23,257};
    const int n=units[set],fixed=(seed/160)&1;
    if (avformat_alloc_output_context2(&s,NULL,"mxf",NULL)<0 || avio_open_dyn_buf(&s->pb)<0) exit(2);
    MXFContext *m=s->priv_data;
    m->index_entries=av_calloc(n+1,sizeof(*m->index_entries)); if (!m->index_entries) exit(2);
    m->time_base=(AVRational){1001,30000}; m->edit_units_count=n; m->edit_unit_byte_count=fixed?56534:0;
    m->last_indexed_edit_unit=(seed/17)*11;
    m->last_key_index=set==12?-3:set==13?2:0;
    for (int i=0;i<tracks;i++) {
        AVStream *st=avformat_new_stream(s,NULL); MXFStreamContext *sc=av_mallocz(sizeof(*sc));
        if (!st||!sc) exit(2);
        st->priv_data=sc; sc->temporal_reordering=(i==(int)(seed%tracks))?reorder:0;
        sc->frame_size=(seed%7==0&&i==1)?0:(735+i*23);
        sc->slice_offset=(1+i)*512; sc->b_picture_count=2; sc->max_gop=1;
    }
    for (int i=0;i<n;i++) {
        MXFIndexEntry *e=m->index_entries+i;
        e->offset=UINT64_C(0x1122334400000000)+i*777;
        e->slice_offset=i*9+3;
        e->flags=!i?0x40:((i%3)?0x30:0x20);
        e->temporal_ref=i;
        if (set==4 && i>0) e->temporal_ref=(i+2)%(n-1)+1;
        if (set==5 || set==11) e->temporal_ref=(i==0)?0:n+1;
        if (set==6 || set==8 || set==10) e->temporal_ref=(i+n-1)%n;
        if (set==12) e->flags=0x20;
        if (set>=14 && i%8==0) e->flags=0x40;
    }
    warnings=errors=0;
    const int rc=mxf_write_index_table_segment(s),size=avio_close_dyn_buf(s->pb,&out);
    s->pb=NULL;
    MXFStreamContext *first=s->streams[0]->priv_data;
    printf("%d %d %d %d %d %d %d %d %u %u\n",seed,rc,size,m->last_key_index,m->last_indexed_edit_unit,
           m->edit_units_count,first->max_gop,first->b_picture_count,warnings,errors);
    if (size<0 || fwrite(out,1,size,stdout)!=(size_t)size) exit(2);
    for (int i=0;i<n;i++) putchar(m->index_entries[i].flags);
    av_free(out); mxf_deinit(s); avformat_free_context(s);
}

int main(void)
{
    av_log_set_callback(count_log);
    for (unsigned i=0;i<320;i++) probe(i);
    return ferror(stdout);
}
