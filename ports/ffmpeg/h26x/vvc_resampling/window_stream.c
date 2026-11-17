/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/cbs.h"
#include "libavcodec/cbs_h266.h"
#include "libavcodec/vvc.h"
#include "libavutil/file.h"

/* Retain the encoded slice data. The two-picture encoder seed uses one PPS,
 * so give its inter picture a distinct PPS before changing its window. */
int main(int argc, char **argv)
{
    CodedBitstreamContext *reader = NULL, *writer = NULL;
    CodedBitstreamFragment stream = {0};
    uint8_t *bytes = NULL;
    size_t size = 0;
    int pictures = 0, pps_count = 0, ret = 1;
    if (argc < 8 || (argc - 3) % 5 || av_file_map(argv[2], &bytes, &size, 0, NULL) < 0 ||
        ff_cbs_init(&reader, AV_CODEC_ID_VVC, NULL) < 0 ||
        ff_cbs_init(&writer, AV_CODEC_ID_VVC, NULL) < 0 ||
        ff_cbs_read(reader, &stream, NULL, bytes, size) < 0)
        goto done;
    if (!strcmp(argv[1], "alternate")) {
        for (int i = 0; i < stream.nb_units; i++) {
            CodedBitstreamUnit *unit = &stream.units[i];
            if (unit->type == VVC_PPS_NUT) {
                if (++pps_count != 1 || ff_cbs_insert_unit_content(&stream, i + 1, unit->type,
                                                      unit->content, unit->content_ref) < 0)
                    goto done;
                CodedBitstreamUnit *copy = &stream.units[++i];
                if (ff_cbs_make_unit_writable(reader, copy) < 0)
                    goto done;
                ((H266RawPPS *)copy->content)->pps_pic_parameter_set_id = 1;
            } else {
                H266RawPictureHeader *ph = NULL;
                if (unit->type == VVC_PH_NUT)
                    ph = &((H266RawPH *)unit->content)->ph_picture_header;
                else if (unit->type <= VVC_GDR_NUT) {
                    H266RawSlice *slice = unit->content;
                    if (slice->header.sh_picture_header_in_slice_header_flag)
                        ph = &slice->header.sh_picture_header;
                }
                if (ph)
                    ph->ph_pic_parameter_set_id = pictures++ != 0;
            }
        }
        if (pictures != 2)
            goto done;
    }
    for (int i = 0; i < stream.nb_units; i++) {
        CodedBitstreamUnit *unit = &stream.units[i];
        if (unit->type != VVC_PPS_NUT)
            continue;
        H266RawPPS *pps = unit->content;
        for (int j = 3; j < argc; j += 5) {
            if (pps->pps_pic_parameter_set_id != atoi(argv[j]))
                continue;
            pps->pps_scaling_window_explicit_signalling_flag = 1;
            pps->pps_scaling_win_left_offset   = atoi(argv[j + 1]);
            pps->pps_scaling_win_right_offset  = atoi(argv[j + 2]);
            pps->pps_scaling_win_top_offset    = atoi(argv[j + 3]);
            pps->pps_scaling_win_bottom_offset = atoi(argv[j + 4]);
        }
    }
    if (ff_cbs_write_fragment_data(writer, &stream) < 0)
        goto done;
    ret = fwrite(stream.data, 1, stream.data_size, stdout) != stream.data_size;
done:
    ff_cbs_fragment_free(&stream);
    ff_cbs_close(&reader);
    ff_cbs_close(&writer);
    av_file_unmap(bytes, size);
    return ret;
}
