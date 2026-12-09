#include "queue.h"
#include <assert.h>

void check_c_frames(void) {
    uint8_t src[] = {41, 43}, dst[2] = {0};
    vv_obj_Key key = {1};
    uint64_t out;

    struct vv_ranges_vive_copy_byte site = {0};
    assert(vv_site_vive_copy_byte(&site, dst, 2, src, 2, &key, &out));
    assert(out == 43 && dst[0] == 43);
    assert(!vv_site_vive_copy_byte(&site, src, 1, src, 2, &key, &out));
    assert(src[0] == 41);
    assert(vv_site_vive_copy_byte(&site, dst, 0, src, 1, &key, &out) && out == 1);

    struct vv_bound_vive_copy_byte frame = {0};
    assert(!vv_run_vive_copy_byte(&frame));
    assert(vv_bind_vive_copy_byte(&frame, dst, 2, src, 2, &key, &out));
    src[1] = 11;
    assert(vv_run_vive_copy_byte(&frame) && out == 11 && dst[0] == 11);
    struct vv_bound_vive_copy_byte moved = frame;
    assert(!vv_run_vive_copy_byte(&moved));
    assert(vv_call_bound_vive_copy_byte(&moved, dst, 2, src, 2, &key, &out));
    assert(vv_call_bound_vive_copy_byte(&moved, src, 2, dst, 2, &key, &out));
    assert(out == 0 && src[0] == 0);
    assert(!vv_call_bound_vive_copy_byte(&moved, src, 2, src, 2, &key, &out));
    assert(!vv_run_vive_copy_byte(&moved));
    struct vv_bound_vive_put update = {0};
    vv_obj_Request left = {4}, right = {0};
    assert(vv_call_retained_vive_put(&update, &right, 0, &left, 1, &key));
    assert(right.field_mode == 5);
    assert(vv_call_retained_vive_put(&update, &left, 0, &right, 1, &key));
    assert(left.field_mode == 6);
    assert(!vv_call_retained_vive_put(&update, &right, 0, &right, 1, &key));
}
