/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_stereo3d.h>
#include <stereo3d_catalog.h>

static void ff_vive_stereo_defaults(AVStereo3D *s)
{
    vive_stereo_defaults((uint8_t *)s, sizeof(*s),
                         offsetof(AVStereo3D, horizontal_disparity_adjustment.den),
                         offsetof(AVStereo3D, horizontal_field_of_view.den), HAVE_BIGENDIAN);
}

AVStereo3D *av_stereo3d_alloc_size(size_t *size)
{
    AVStereo3D *stereo = av_malloc(sizeof(*stereo));
    if (!stereo)
        return NULL;
    ff_vive_stereo_defaults(stereo);
    if (size)
        *size = sizeof(*stereo);
    return stereo;
}

AVStereo3D *av_stereo3d_alloc(void)
{
    return av_stereo3d_alloc_size(NULL);
}

AVStereo3D *av_stereo3d_create_side_data(AVFrame *frame)
{
    AVFrameSideData *sd = av_frame_new_side_data(frame, AV_FRAME_DATA_STEREO3D, sizeof(AVStereo3D));
    if (!sd)
        return NULL;
    ff_vive_stereo_defaults((AVStereo3D *)sd->data);
    return (AVStereo3D *)sd->data;
}

static const char *ff_vive_stereo_name(const uint8_t *offsets, size_t size, unsigned id)
{
    uint64_t at;
    vive_stereo_name(offsets, size, id, &at);
    return stereo_labels + at;
}

static int ff_vive_stereo_find(const uint8_t *offsets, size_t size, const char *text)
{
    uint64_t id;
    vive_stereo_from_name((const uint8_t *)text, av_strnlen(text, STEREO_LONGEST_NAME),
                          (const uint8_t *)stereo_labels, sizeof(stereo_labels), offsets, size, &id);
    return (int)id;
}

const char *av_stereo3d_type_name(unsigned id) { return ff_vive_stereo_name(stereo_types, sizeof(stereo_types), id); }
const char *av_stereo3d_view_name(unsigned id) { return ff_vive_stereo_name(stereo_views, sizeof(stereo_views), id); }
const char *av_stereo3d_primary_eye_name(unsigned id) { return ff_vive_stereo_name(stereo_eyes, sizeof(stereo_eyes), id); }
int av_stereo3d_from_name(const char *s) { return ff_vive_stereo_find(stereo_types, sizeof(stereo_types), s); }
int av_stereo3d_view_from_name(const char *s) { return ff_vive_stereo_find(stereo_views, sizeof(stereo_views), s); }
int av_stereo3d_primary_eye_from_name(const char *s) { return ff_vive_stereo_find(stereo_eyes, sizeof(stereo_eyes), s); }
