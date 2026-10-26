#include "image_buffer.h"
#include <stdlib.h>
#include <string.h>

static const char *const formats[] = {
    [VIVE_SWS_MONOW] = "monow", [VIVE_SWS_MONOB] = "monob",
    [VIVE_SWS_GRAY] = "gray", [VIVE_SWS_GRAY16BE] = "gray16be",
    [VIVE_SWS_RGB24] = "rgb24", [VIVE_SWS_RGB48BE] = "rgb48be",
    [VIVE_SWS_RGBA] = "rgba", [VIVE_SWS_YA8] = "ya8", [VIVE_SWS_YA16BE] = "ya16be"
};

static unsigned format_id(const char *name) {
    unsigned i = 0;
    while (i < sizeof formats / sizeof *formats && strcmp(name, formats[i])) ++i;
    return i;
}

static bool transform(const uint8_t *src, uint64_t size, unsigned from, unsigned to,
                      uint64_t sw, uint64_t sh, uint64_t dw, uint64_t dh,
                      enum ViveSwsFilter mode, uint8_t **result, uint64_t *used) {
    uint64_t sr, dr, written;
    if (!vive_sws_row_bytes(from,sw,&sr) || !vive_sws_row_bytes(to,dw,&dr) ||
        !dh || dh>SIZE_MAX/dr) return false;
    size_t capacity=dh*dr;
    uint8_t *dst=malloc(capacity);
    if (!dst) return false;
    bool ok = sw!=dw || sh!=dh
        ? vive_sws_resize(src,size,dst,capacity,from,mode,sw,sh,dw,dh,sr,dr,&written)
        : vive_sws_image(src,size,dst,capacity,from,to,sw,sh,sr,dr,&written);
    if (!ok || written!=capacity) {
        free(dst);
        return false;
    }
    *result=dst;
    *used=written;
    return true;
}

bool vive_render_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                       const char *source_format, const char *requested_format,
                       struct ViveImageTarget target) {
    const char *name=requested_format ? requested_format : source_format;
    bool resize=target.width && (target.width!=width || target.height!=height);
    bool convert=strcmp(source_format,name)!=0;
    if (!resize && !convert) return true;
    unsigned from=format_id(source_format), to=format_id(name);
    if (convert && from!=VIVE_SWS_RGBA && to!=VIVE_SWS_RGBA) return false;
    /* RGB24 and RGBA share filtered color components. Appending opaque alpha
     * or discarding filtered alpha does not alter their RGB samples. */
    if (resize && convert && !((from==VIVE_SWS_RGB24 && to==VIVE_SWS_RGBA) ||
                               (from==VIVE_SWS_RGBA && to==VIVE_SWS_RGB24))) return false;
    uint64_t dw=resize ? target.width : width, dh=resize ? target.height : height;
    uint8_t *resized=NULL, *result=NULL;
    uint64_t used=*size;
    if (resize && !transform(*data,used,from,from,width,height,dw,dh,target.filter,&resized,&used))
        return false;
    if (convert) {
        bool ok=transform(resized ? resized : *data,used,from,to,dw,dh,dw,dh,target.filter,&result,&used);
        free(resized);
        if (!ok) return false;
    } else result=resized;
    free(*data);
    *data=result;
    *size=used;
    return true;
}

bool vive_reformat_image(uint8_t **data, uint64_t *size, uint64_t width, uint64_t height,
                         const char *source_format, const char *requested_format) {
    return vive_render_image(data,size,width,height,source_format,requested_format,
                             (struct ViveImageTarget){ .filter=VIVE_SWS_BICUBIC });
}
