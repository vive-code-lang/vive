/* SPDX-License-Identifier: LGPL-2.1-or-later */
enum { SKELETON_SKIP, SKELETON_CLOCK, SKELETON_BONE, SKELETON_SHORT, SKELETON_VERSION };
enum { BONE_SKIP, BONE_MISSING, BONE_DUPLICATE, BONE_INSTALL };

static int skeleton_header(AVFormatContext *s, int idx)
{
    struct ogg *ogg = s->priv_data;
    struct ogg_stream *os = ogg->streams + idx;
    AVStream *st = s->streams[idx];
    uint64_t action, first, second;
    st->codecpar->codec_type = AVMEDIA_TYPE_DATA;
    if (!vive_ogg_skeleton_header(os->buf + os->pstart, os->psize, os->flags & OGG_FLAG_EOS,
                                  &action, &first, &second))
        return -1;
    switch (action) {
    case SKELETON_SHORT:
        return -1;
    case SKELETON_VERSION:
        av_log(s, AV_LOG_WARNING, "Unknown skeleton version %d.%d\n", (int)first, (int)second);
        return -1;
    case SKELETON_CLOCK:
        avpriv_set_pts_info(st, 64, 1, second);
        os->lastpts = st->start_time = first;
        break;
    case SKELETON_BONE: {
        int target_idx = ogg_find_stream(ogg, first);
        struct ogg_stream *target = target_idx < 0 ? NULL : ogg->streams + target_idx;
        uint64_t bone;
        if (!vive_ogg_skeleton_bone(!!target, target ? target->start_granule : OGG_NOGRANULE_VALUE,
                                    second, &bone))
            return -1;
        if (bone == BONE_MISSING)
            av_log(s, AV_LOG_WARNING, "Serial number in fisbone doesn't match any stream\n");
        else if (bone == BONE_DUPLICATE)
            av_log(s, AV_LOG_WARNING, "Multiple fisbone for the same stream\n");
        else if (bone == BONE_INSTALL)
            target->start_granule = second;
        break;
    }
    }
    return 1;
}
