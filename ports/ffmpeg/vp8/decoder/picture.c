/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "vp8_picture.h"
#include <stdlib.h>
#include <string.h>

bool vp8_packet_prepare(VP8Packet *p, const uint8_t *prior_config, const uint8_t *src, size_t size, size_t padding, uint64_t discard)
{
    p->padding=padding;
    if (!vive_vp8_frame_header(src,size,&p->key,&p->version,&p->show,&p->w,&p->h,&p->offset,&p->size))
        return false;
    if (prior_config)
        memcpy(p->config,prior_config,sizeof p->config);
    else
        memset(p->config,0,sizeof p->config);
    return vive_vp8_packet_policy(src,size+padding,p->config,sizeof p->config,p->parts,sizeof p->parts,
        size,p->key,p->offset,p->size,discard,padding!=0,&p->skip,&p->referenced,&p->color,&p->state,&p->tokens);
}

static VP8Status allocate_picture(VP8Picture *p, size_t w, size_t h)
{
    uint64_t cols, rows;
    if (!vive_vp8_picture_grid(w,h,&cols,&rows))
        return VP8_INVALID;
    size_t blocks=cols*rows;
    if (p->storage && p->w==w && p->h==h) {
        memset(p->storage,0,blocks*(32+384));
        return VP8_OK;
    }
    uint8_t *storage=calloc(blocks, 32+384);
    if (!storage)
        return VP8_NO_MEMORY;
    free(p->storage);
    *p=(VP8Picture){.w=w,.h=h,.cols=cols,.rows=rows,.blocks=blocks,.storage=storage,.modes=storage,
                    .y=storage+blocks*32,.u=storage+blocks*(32+256),.v=storage+blocks*(32+256+64)};
    return VP8_OK;
}

static VP8Status key_picture(VP8Picture *p, const VP8Packet *header, const uint8_t *src, size_t size, uint64_t discard)
{
    uint8_t coeff[800], edge[64], states[72];
    size_t context_size=(p->cols+1)*9, b=p->blocks;
    uint8_t *context=malloc(context_size);
    uint64_t n;
    if (!context)
        return VP8_NO_MEMORY;
    bool ok=vive_vp8_prepared_key_raster(src,size+header->padding,header->config,sizeof header->config,p->modes,b*32,context,context_size,
        coeff,sizeof coeff,edge,sizeof edge,header->parts,sizeof header->parts,states,sizeof states,
        p->y,b*256,p->u,b*64,p->v,b*64,p->cols,p->rows,header->offset,header->size,header->state,header->tokens,discard,header->padding!=0,&n);
    if (ok)
        p->complete=n;
    free(context);
    return ok ? VP8_OK : VP8_INVALID;
}

bool vp8_picture_crop(const VP8Picture *p, uint8_t *dst, size_t cap, uint64_t *written)
{
    size_t cw=(p->w+1)/2, ch=(p->h+1)/2, ys=p->w*p->h, cs=cw*ch, total=ys+2*cs;
    uint64_t n;
    if (cap<total ||
        !vive_vp8_crop(p->y,p->blocks*256,dst,ys,p->cols*16,p->w,p->h,&n) ||
        !vive_vp8_crop(p->u,p->blocks*64,dst+ys,cs,p->cols*8,cw,ch,&n) ||
        !vive_vp8_crop(p->v,p->blocks*64,dst+ys+cs,cs,p->cols*8,cw,ch,&n))
        return false;
    *written=total;
    return true;
}

static VP8Status inter_picture(VP8Picture *p, const VP8Picture *prev, const VP8Picture *last,
                          const VP8Picture *gold, const VP8Picture *alt,
                          const uint8_t *src, size_t size, const VP8Packet *header, uint64_t discard)
{
    uint8_t coeff[800], edge[64], mc[777], states[72];
    size_t context_size=(p->cols+1)*9, b=p->blocks, ref_size=b*384;
    uint8_t *context=malloc(context_size+b*64);
    uint64_t n;
    VP8InterRaster *raster=header->padding ? vive_vp8_padded_inter_raster : vive_vp8_inter_raster;
    if (!context)
        return VP8_NO_MEMORY;
    bool ok=raster(src,size+header->padding,header->config,sizeof header->config,prev->modes,b*32,p->modes,b*32,
        last->y,ref_size,gold->y,ref_size,alt->y,ref_size,context,context_size,coeff,sizeof coeff,edge,sizeof edge,mc,sizeof mc,
        context+context_size,b*64,header->parts,sizeof header->parts,states,sizeof states,p->y,b*256,p->u,b*64,p->v,b*64,
        p->cols,p->rows,header->offset,header->size,header->state,header->tokens,header->version,discard,&n);
    if (ok)
        p->complete=header->padding ? n : b;
    free(context);
    return ok ? VP8_OK : VP8_INVALID;
}

VP8Status vp8_video_step(VP8Video *video, VP8Packet *header, const uint8_t *src, size_t size,
                         uint64_t filter, VP8Picture **frame)
{
    uint64_t slot, refs, changed;
    VP8Picture *output = NULL;
    uint8_t *config = header->config;

    if (!header->skip) {
        if (!vive_vp8_free_slot(video->refs, &slot))
            return VP8_INVALID;
        output = &video->pictures[slot];
        VP8Status status;
        if (header->key) {
            status = allocate_picture(output, header->w, header->h);
            if (status == VP8_OK)
                status = key_picture(output, header, src, size, filter);
        } else {
            if (video->refs == UINT32_MAX)
                return VP8_INVALID;
            VP8Picture *prior = &video->pictures[video->refs & 255];
            status = allocate_picture(output, prior->w, prior->h);
            if (status == VP8_OK) {
                const VP8Picture *last = &video->pictures[(video->refs >> 8) & 255];
                const VP8Picture *gold = &video->pictures[(video->refs >> 16) & 255];
                const VP8Picture *alt = &video->pictures[(video->refs >> 24) & 255];
                status = inter_picture(output, prior, last, gold, alt, src, size, header, filter);
            }
        }
        if (status != VP8_OK)
            return status;
        if (!vive_vp8_next_refs(config, VP8_CONFIG_BYTES, video->refs, slot, header->key, &refs))
            return VP8_INVALID;
    }
    bool entropy = header->key
        ? vive_vp8_key_entropy(config, VP8_CONFIG_BYTES, &changed)
        : vive_vp8_restore_entropy(config, VP8_CONFIG_BYTES, video->config, sizeof(video->config), &changed);
    if (!entropy)
        return VP8_INVALID;
    memcpy(video->config, config, sizeof(video->config));
    if (output)
        video->refs = refs;
    *frame = output;
    return VP8_OK;
}

VP8Status vp8_video_packet(VP8Video *video, const uint8_t *src, size_t size,
                           VP8Picture **frame, bool *show)
{
    VP8Packet header;
    if (!vp8_packet_prepare(&header, video->config, src, size, 0, 0))
        return VP8_INVALID;
    *show = header.show;
    return vp8_video_step(video, &header, src, size, 0, frame);
}

void vp8_video_clear(VP8Video *video)
{
    for (unsigned i = 0; i < 5; i++)
        free(video->pictures[i].storage);
    memset(video->pictures, 0, sizeof(video->pictures));
    video->refs = UINT32_MAX;
}
