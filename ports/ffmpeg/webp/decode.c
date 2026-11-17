/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "webp.h"
#include "entropy_image.h"
#include <errno.h>
#include "vive_core.h"

/* The host owns transient storage between the checked entropy and transform
 * calls. Everything that reads compressed bits or reconstructs pixels is Vive. */
bool vive_webp_transform_header(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,
                                uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *,uint64_t *);
bool vive_webp_entropy_header(const uint8_t *,size_t,uint64_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);
bool vive_webp_meta_count(const uint8_t *,size_t,uint64_t *);
bool vive_webp_bank_info(uint64_t,uint64_t *,uint64_t *);
bool vive_webp_groups(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,
                      uint64_t,uint64_t,uint64_t,uint64_t *);
#ifdef VIVE_WEBP_REGISTERED
bool vive_webp_registered_pixels(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                                 uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,
                                 uint64_t,uint64_t *);
#else
bool vive_webp_pixels(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
                      uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#endif
bool vive_webp_restore_predict(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_webp_restore_color(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_webp_restore_palette(uint8_t *,size_t,uint64_t *);
bool vive_webp_expand(const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);
bool vive_webp_rgba(const uint8_t *,size_t,uint8_t *,size_t,uint64_t *);

struct Plane { uint8_t *data; size_t size; };
struct Reader { const uint8_t *data; size_t size, payload; uint64_t pos; int error; };
struct Transform { uint64_t kind, width, scale; struct Plane map; };

static bool allocate_plane(struct Reader *r,struct Plane *plane,uint64_t w,uint64_t h)
{
    /* All dimensions descend from the checked 14-bit file header. */
    plane->size=(size_t)(w*h*4);
    plane->data=malloc(plane->size);
    if (!plane->data) r->error=ENOMEM;
    return plane->data!=NULL;
}

static bool entropy_image(struct Reader *r,uint64_t w,uint64_t h,bool main,struct Plane *out)
{
    uint64_t bits,tile,groups=1,green,bank;
    uint8_t lens[280+2048],code[64+19*2];
    struct Plane meta={0};
    uint8_t *tables=NULL,*cache=NULL;
    bool ok=false;
    if(!vive_webp_entropy_header(r->data,r->size,r->pos,main,&bits,&tile,&r->pos)) goto done;
    if(tile) {
        uint64_t round=(UINT64_C(1)<<tile)-1;
        if(!entropy_image(r,(w+round)>>tile,(h+round)>>tile,false,&meta) ||
           !vive_webp_meta_count(meta.data,meta.size,&groups)) goto done;
    }
    /* Each of the five trees in every group needs at least four encoded bits. */
    if(groups>(r->size*UINT64_C(8)-r->pos)/20 || !vive_webp_bank_info(bits,&green,&bank)) goto done;
    size_t table_size=(size_t)(groups*bank);
    tables=malloc(table_size);
    if(!tables) { r->error=ENOMEM;goto done; }
    if(!vive_webp_groups(r->data,r->size,tables,table_size,lens,sizeof lens,code,sizeof code,
                                    r->pos,groups,bits,&r->pos)) goto done;
    size_t cache_size=bits ? (size_t)4<<bits : 0;
    if(cache_size && !(cache=calloc(1,cache_size))) { r->error=ENOMEM;goto done; }
    if(!allocate_plane(r,out,w,h)) goto done;
#ifdef VIVE_WEBP_REGISTERED
    ok=vive_webp_registered_pixels(r->data,r->size,tables,table_size,meta.data,meta.size,
                                   cache,cache_size,out->data,out->size,r->pos,w,h,bits,tile,
                                   r->payload*UINT64_C(8),&r->pos);
#else
    ok=vive_webp_pixels(r->data,r->size,tables,table_size,meta.data,meta.size,cache,cache_size,out->data,out->size,
                        r->pos,w,h,bits,tile,&r->pos);
#endif
done:
    free(tables);free(cache);free(meta.data);
    return ok;
}

static bool restore(struct Reader *r,struct Transform *t,uint64_t height,struct Plane *image)
{
    uint64_t n;
    if(t->kind==0)
        return vive_webp_restore_predict(image->data,image->size,t->map.data,t->map.size,t->width,height,t->scale,&n);
    if(t->kind==1 || t->kind==2)
        return vive_webp_restore_color(image->data,image->size,t->map.data,t->map.size,t->width,height,t->scale,&n);
    struct Plane expanded={0};
    if(!vive_webp_restore_palette(t->map.data,t->map.size,&n) || !allocate_plane(r,&expanded,t->width,height)) return false;
    if(!vive_webp_expand(image->data,image->size,t->map.data,t->map.size,expanded.data,expanded.size,t->width,height,t->scale,&n)) {
        free(expanded.data);
        return false;
    }
    free(image->data);
    *image=expanded;
    return true;
}

int webp_entropy_argb(const uint8_t *data, size_t size, size_t payload, uint64_t w, uint64_t h, uint8_t **pixels)
{
    struct Reader r={data,size,payload,0,EINVAL};
    struct Transform transforms[4]={0};
    struct Plane image={0};
    uint64_t seen=0,width=w,kind,scale,aux_w,aux_h,next_width;
    size_t count=0;
    for(;;) {
        if(!vive_webp_transform_header(r.data,r.size,r.pos,seen,width,h,&kind,&scale,&aux_w,&aux_h,&next_width,&r.pos)) goto done;
        if(kind==4) break;
        struct Transform *t=&transforms[count++];
        t->kind=kind;t->scale=scale;t->width=width;
        if(aux_w && !entropy_image(&r,aux_w,aux_h,false,&t->map)) goto done;
        seen|=UINT64_C(1)<<kind;
        width=next_width;
    }
    if(!entropy_image(&r,width,h,true,&image)) goto done;
    for(size_t i=count;i>0;i--) if(!restore(&r,&transforms[i-1],h,&image)) goto done;
    *pixels=image.data;
    image.data=NULL;
    r.error=0;
done:
    for(size_t i=0;i<count;i++) free(transforms[i].map.data);
    free(image.data);
    return r.error;
}

static bool decode(const uint8_t *src,size_t size,uint8_t *dst,size_t capacity,uint64_t *written,bool rgba)
{
    uint64_t w,h,alpha,offset,payload;
    if(!vv_byte_range_valid(written,sizeof *written) || !vv_byte_range_valid(src,size) || !vv_byte_range_valid(dst,capacity) ||
       vv_byte_ranges_overlap(src,size,dst,capacity) || vv_byte_ranges_overlap(dst,capacity,written,sizeof *written) ||
       vv_byte_ranges_overlap(src,size,written,sizeof *written) ||
       !vive_webp_info(src,size,&w,&h,&alpha,&offset,&payload) || w*h*4>capacity) return false;
    uint8_t *pixels;
    if(webp_entropy_argb(src+offset+5,(size_t)payload-5,(size_t)payload-5,w,h,&pixels)) return false;
    size_t bytes=(size_t)(w*h*4);
    bool ok=true;
    if(rgba) ok=vive_webp_rgba(pixels,bytes,dst,capacity,written);
    else { memcpy(dst,pixels,bytes);*written=bytes; }
    free(pixels);
    return ok;
}


bool webp_decode_rgba(const uint8_t *src,size_t size,uint8_t *rgba,size_t capacity,uint64_t *written)
{
    return decode(src,size,rgba,capacity,written,true);
}

bool webp_decode_argb(const uint8_t *src,size_t size,uint8_t *argb,size_t capacity,uint64_t *written)
{
    return decode(src,size,argb,capacity,written,false);
}
