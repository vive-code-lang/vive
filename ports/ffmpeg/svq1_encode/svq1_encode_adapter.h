/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_SVQ1_ENCODE_LOCAL
#include VIVE_SVQ1_ENCODE_LOCAL
#else
#include "svq1_encode.h"
#endif

typedef struct SVQ1VQ {
    SVQ1EncContext *s;
    PutBitContext saved[6][6];
} SVQ1VQ;

bool ff_vive_svq1_put(uint64_t job, uint64_t level, uint64_t width, uint64_t value)
{
    SVQ1VQ *v=(SVQ1VQ *)(uintptr_t)job;
    put_bits(&v->s->reorder_pb[level],width,value);
    return true;
}

bool ff_vive_svq1_checkpoint(uint64_t job,uint64_t level,uint64_t restore)
{
    SVQ1VQ *v=(SVQ1VQ *)(uintptr_t)job;
    size_t size=level*sizeof(*v->s->reorder_pb);
    if(restore)memcpy(v->s->reorder_pb,v->saved[level],size);
    else memcpy(v->saved[level],v->s->reorder_pb,size);
    return true;
}

static int encode_block(SVQ1EncContext *s,uint8_t *src,uint8_t *ref,uint8_t *decoded,int stride,
                        unsigned level,int threshold,int lambda,int intra)
{
    SVQ1VQ job={.s=s};
    const int8_t *const *books=intra?ff_svq1_intra_codebooks:ff_svq1_inter_codebooks;
    const uint8_t *sums=intra?(const uint8_t *)svq1_intra_codebook_sum:(const uint8_t *)svq1_inter_codebook_sum;
    const uint8_t *stages=intra?(const uint8_t *)ff_svq1_intra_multistage_vlc:(const uint8_t *)ff_svq1_inter_multistage_vlc;
    const uint8_t *means=intra?(const uint8_t*)ff_svq1_intra_mean_vlc:(const uint8_t*)ff_svq1_inter_mean_vlc;
    int w=2<<((level+2)>>1), h=2<<((level+1)>>1);
    size_t span=(size_t)(h-1)*stride+w;
    uint64_t score;
    av_assert0(vive_svq1_encode_block((uintptr_t)&job,src,span,ref,span,
               (const uint8_t*)books[0],768,(const uint8_t*)books[1],1536,
               (const uint8_t*)books[2],3072,(const uint8_t*)books[3],6144,
               sums,sizeof(svq1_intra_codebook_sum),stages,sizeof(ff_svq1_intra_multistage_vlc),
               means,intra?sizeof(ff_svq1_intra_mean_vlc):sizeof(ff_svq1_inter_mean_vlc),
               decoded,span,(uint8_t*)s->encoded_block_levels,sizeof(s->encoded_block_levels),
               0,stride,level,threshold,lambda,intra,HAVE_BIGENDIAN,&score));
    return (int)score;
}

#include "svq1_plane_host.h"
#include "svq1_stream_host.h"
