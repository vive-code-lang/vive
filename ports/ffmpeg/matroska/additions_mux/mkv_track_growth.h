/* SPDX-License-Identifier: LGPL-2.1-or-later */

/* Info and Tracks are consecutive buffered masters after SeekHead padding.
 * Growing Tracks into that padding keeps the position of every cluster. */
static int mkv_grow_track_mappings(MatroskaMuxContext *mkv, unsigned count)
{
    AVIOContext *bc = mkv->track.bc;
    uint8_t *data;
    int size, end, shift, growth = 0;

    for (unsigned i = 0; i < count; i++)
        if (mkv->tracks[i].max_blockaddid == 5)
            growth += 11;
    if (!growth)
        return 0;

    end = avio_get_dyn_buf(bc, &data);
    avio_seek(bc, end, SEEK_SET);
    ffio_fill(bc, 0, growth);
    avio_flush(bc);
    size = avio_get_dyn_buf(bc, &data);
    if (bc->error < 0)
        return bc->error;

    shift = growth;
    for (unsigned i = count; shift && i; i--) {
        mkv_track *track = &mkv->tracks[i - 1];
        int offset = track->blockadditionmapping_offset;
        if (track->max_blockaddid == 5) {
            if (!vive_mkw_open_slot(data, size, track->entry_size_offset, offset, end, shift))
                return AVERROR_BUG;
            end = offset;
            shift -= 11;
        }
        track->blockadditionmapping_offset += shift;
    }

    growth += ebml_length_size(size) - ebml_length_size(size - growth);
    mkv->seekhead.reserved_size -= growth;
    mkv->info.pos -= growth;
    mkv->track.pos -= growth;
    for (int i = 0; i < mkv->seekhead.num_entries; i++) {
        mkv_seekhead_entry *entry = &mkv->seekhead.entries[i];
        if (entry->elementid == MATROSKA_ID_INFO || entry->elementid == MATROSKA_ID_TRACKS)
            entry->segmentpos -= growth;
    }
    return 0;
}
