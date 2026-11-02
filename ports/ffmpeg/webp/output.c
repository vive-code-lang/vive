/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "output.h"
#include "webp.h"
#include "vive_core.h"
#include <stdlib.h>
#include <string.h>

bool vive_webp_output_pixels(const uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t *);

bool webp_output_layout(const char *format,uint64_t *layout)
{
    static const char *const formats[]={"rgba","bgra","argb","abgr","rgb24","bgr24","gray","pal8"};
    for(size_t i=0;i<sizeof formats/sizeof *formats;i++) if(!strcmp(formats[i],format)) {
        *layout=i;
        return true;
    }
    return false;
}

bool webp_encode_ffmpeg(const uint8_t *src,size_t length,uint8_t *dst,size_t capacity,uint64_t width,
                        uint64_t height,uint64_t layout,uint64_t *written)
{
    uint64_t bound,n;
    if(!vv_byte_range_valid(src,length) || !vv_byte_range_valid(dst,capacity) || !vv_byte_range_valid(written,sizeof *written) ||
       vv_byte_ranges_overlap(src,length,dst,capacity) || vv_byte_ranges_overlap(src,length,written,sizeof *written) ||
       vv_byte_ranges_overlap(dst,capacity,written,sizeof *written) ||
       !vive_webp_output_plan(length,width,height,layout,&bound) || bound>capacity) return false;
    size_t size=(size_t)(width*height*4);
    uint8_t *rgba=malloc(size);
    bool ok=rgba && vive_webp_output_pixels(src,length,rgba,size,width,height,layout,&n) &&
            vive_webp_encode(rgba,size,NULL,0,dst,capacity,width,height,written);
    free(rgba);
    return ok;
}
