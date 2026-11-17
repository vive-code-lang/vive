/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_MXF_PARTITION_LOCAL
#include VIVE_MXF_PARTITION_LOCAL
#else
#include "mxf_partition.h"
#endif

typedef struct MXFPartitionRead { MXFContext *m; UID op; } MXFPartitionRead;
static MXFPartitionRead *part_job(uint64_t h) { return (MXFPartitionRead*)(uintptr_t)h; }
static MXFContext *part_mxf(uint64_t h) { return part_job(h)->m; }
bool ff_vive_mxf_part_rb32(uint64_t io,uint64_t *v){*v=avio_rb32((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_part_rb64(uint64_t io,uint64_t *v){*v=avio_rb64((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_part_tell(uint64_t io,uint64_t *v){*v=avio_tell((AVIOContext*)(uintptr_t)io);return true;}
bool ff_vive_mxf_part_skip(uint64_t io,uint64_t n){avio_skip((AVIOContext*)(uintptr_t)io,n);return true;}
bool ff_vive_mxf_add_partition(uint64_t h,uint64_t slot,uint64_t total,uint64_t forward,uint64_t offset,uint64_t length,uint64_t *ok)
{
    MXFContext *m=part_mxf(h);
    MXFPartition *p=av_realloc_array(m->partitions,total+1,sizeof(*p));
    *ok=!!p;
    if(!p)return true;
    m->partitions=p;
    if(slot<total)memmove(p+slot+1,p+slot,(total-slot)*sizeof(*p));
    m->last_forward_partition=forward;m->partitions_count=total+1;m->current_partition=p+slot;
    memset(p+slot,0,sizeof(*p));p[slot].pack_ofs=offset;p[slot].pack_length=length;
    return true;
}
bool ff_vive_mxf_set_partition(uint64_t h,uint64_t f,uint64_t v)
{
    MXFPartition *p=part_mxf(h)->current_partition;
    switch(f) {
    case 0:p->type=v;break;case 1:p->closed=v;break;case 2:p->complete=v;break;case 3:p->kag_size=v;break;
    case 4:p->previous_partition=v;break;case 5:p->header_byte_count=v;break;case 6:p->index_byte_count=v;break;
    case 7:p->index_sid=v;break;case 8:p->body_offset=v;break;case 9:p->body_sid=v;break;
    }
    return true;
}
bool ff_vive_mxf_partition_uid(uint64_t h,uint64_t io,uint64_t *rc,uint64_t *a,uint64_t *b)
{
    MXFPartitionRead *j=part_job(h);
    *rc=ffio_read_size((AVIOContext*)(uintptr_t)io,j->op,sizeof(UID));*a=j->op[12];*b=j->op[13];return true;
}
bool ff_vive_mxf_partition_metadata(uint64_t h)
{
    MXFPartitionRead *j=part_job(h);char text[36];
    snprintf(text,sizeof(text),"%08x.%08x.%08x.%08x",AV_RB32(j->op),AV_RB32(j->op+4),AV_RB32(j->op+8),AV_RB32(j->op+12));
    av_dict_set(&j->m->fc->metadata,"operational_pattern_ul",text,0);return true;
}
bool ff_vive_mxf_prior_partition(uint64_t h,uint64_t i,uint64_t *v){*v=part_mxf(h)->partitions[i].pack_ofs;return true;}
bool ff_vive_mxf_footer_partition(uint64_t h,uint64_t v){part_mxf(h)->footer_partition=v;return true;}
bool ff_vive_mxf_pattern(uint64_t h,uint64_t v){part_mxf(h)->op=v;return true;}
bool ff_vive_mxf_partition_issue(uint64_t h,uint64_t k,uint64_t a,uint64_t b)
{
    AVFormatContext *s=part_mxf(h)->fc;
    switch(k) {
    case 0:avpriv_request_sample((void*)(uintptr_t)b,"Primer pack item length %d",(int)a);break;
    case 1:av_log(s,AV_LOG_ERROR,"item_num %d is too large\n",(int)a);break;
    case 2:av_log(s,AV_LOG_VERBOSE,"Multiple primer packs\n");break;
    case 3:av_log(s,AV_LOG_ERROR,"unknown partition type %i\n",(int)a);break;
    case 4:av_log(s,AV_LOG_ERROR,"this_partition %"PRId64" mismatches %"PRId64"\n",(int64_t)a,(int64_t)b);break;
    case 5:av_log(s,AV_LOG_ERROR,"Failed reading UID\n");break;
    case 6:av_log(s,AV_LOG_ERROR,"PreviousPartition equal to ThisPartition %"PRIx64"\n",a);break;
    case 7:av_log(s,AV_LOG_ERROR,"Overriding PreviousPartition with %"PRIx64"\n",a);break;
    case 8:av_log(s,AV_LOG_ERROR,"inconsistent FooterPartition value: %"PRIu64" != %"PRIu64"\n",a,b);break;
    case 9:av_log(s,AV_LOG_ERROR,"PreviousPartition points to this partition or forward\n");break;
    case 10:av_log(s,AV_LOG_WARNING,"\"OPAtom\" with %"PRIu32" ECs - assuming %s\n",(uint32_t)a,b==OP1a?"OP1a":"OPAtom");break;
    case 11:av_log(s,AV_LOG_ERROR,"unknown operational pattern: %02xh %02xh - guessing OP1a\n",(unsigned)a,(unsigned)b);break;
    case 12:av_log(s,AV_LOG_WARNING,"invalid KAGSize %"PRId32" - guessing ",(int32_t)a);av_log(s,AV_LOG_WARNING,"%"PRId32"\n",(int32_t)b);break;
    }
    return true;
}
bool ff_vive_mxf_partition_trace(uint64_t h,uint64_t at,uint64_t prev,uint64_t end,uint64_t ix,uint64_t body)
{
    av_log(part_mxf(h)->fc,AV_LOG_TRACE,"PartitionPack: ThisPartition = 0x%"PRIX64", PreviousPartition = 0x%"PRIX64", FooterPartition = 0x%"PRIX64", IndexSID = %i, BodySID = %i\n",at,prev,end,(int)ix,(int)body);
    return true;
}
bool ff_vive_mxf_primer_new(uint64_t h,uint64_t n,uint64_t len,uint64_t *ok)
{
    MXFContext *m=part_mxf(h);av_free(m->local_tags);m->local_tags_count=0;m->local_tags=av_calloc(n,len);
    *ok=!!m->local_tags;if(*ok)m->local_tags_count=n;return true;
}
bool ff_vive_mxf_primer_bytes(uint64_t h,uint64_t io,uint64_t n){avio_read((AVIOContext*)(uintptr_t)io,part_mxf(h)->local_tags,n);return true;}

static int mxf_read_primer_pack(void *arg,AVIOContext *pb,int tag,int size,UID uid,int64_t off)
{
    MXFPartitionRead j={.m=arg};uint64_t rc;
    av_assert0(vive_mxf_primer((uintptr_t)&j,(uintptr_t)pb,!!j.m->local_tags,AVERROR_INVALIDDATA,AVERROR_PATCHWELCOME,AVERROR(ENOMEM),&rc));
    return (int)rc;
}
static int mxf_read_partition_pack(void *arg,AVIOContext *pb,int tag,int size,UID uid,int64_t off)
{
    MXFContext *m=arg;MXFPartitionRead j={.m=m};uint64_t rc;
    av_assert0(off>=m->run_in);
    av_assert0(vive_mxf_partition_pack((uintptr_t)&j,(uintptr_t)pb,uid,sizeof(UID),off,size,m->run_in,m->partitions_count,
               m->parsing_backward,m->last_forward_partition,m->footer_partition,m->op,AVERROR_INVALIDDATA,AVERROR(ENOMEM),&rc));
    return (int)rc;
}
static uint64_t partition_score(MXFPartition *p)
{
    uint64_t score;
    av_assert0(vive_mxf_partition_score(!!p,p?p->type:0,p?p->complete:0,p?p->closed:0,p?p->pack_ofs:0,&score));
    return score;
}
typedef struct MXFNewSet { MXFMetadataSetGroup *g;MXFMetadataSet **set;enum MXFMetadataSetType type; } MXFNewSet;
bool ff_vive_mxf_set_match(uint64_t h,uint64_t i,uint64_t *eq,uint64_t *s)
{
    MXFNewSet *j=(MXFNewSet*)(uintptr_t)h;MXFMetadataSet *e=j->g->metadata_sets[i];
    *eq=!memcmp((*j->set)->uid,e->uid,sizeof(UID));*s=e->partition_score;return true;
}
bool ff_vive_mxf_set_discard(uint64_t h){MXFNewSet *j=(MXFNewSet*)(uintptr_t)h;mxf_free_metadataset(j->set,j->type);return true;}
bool ff_vive_mxf_append_set(uint64_t h,uint64_t *r)
{MXFNewSet *j=(MXFNewSet*)(uintptr_t)h;*r=av_dynarray_add_nofree(&j->g->metadata_sets,&j->g->metadata_sets_count,*j->set);return true;}
static int mxf_add_metadata_set(MXFContext *m,MXFMetadataSet **set,enum MXFMetadataSetType type)
{
    MXFNewSet j={m->metadata_set_groups+type,set,type};uint64_t rc;
    av_assert0(vive_mxf_metadata_add((uintptr_t)&j,j.g->metadata_sets_count,type==IndexTableSegment,(*set)->partition_score,&rc));
    return (int)rc;
}
