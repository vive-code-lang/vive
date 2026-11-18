/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_MXF_HEADER_LOCAL
#include VIVE_MXF_HEADER_LOCAL
#else
#include "mxf_header.h"
#endif

/* A synchronous header walk borrows the format context. The item callback
 * owns meta between allocation and publication (or release on error). */
typedef struct MXFHeaderReader {
    AVFormatContext *s;
    KLVPacket packet;
    const MXFMetadataReadTableEntry *entry;
    MXFMetadataSet *meta;
    UID tag_uid;
} MXFHeaderReader;

static MXFHeaderReader *mxh_reader(uint64_t job) { return (MXFHeaderReader *)(uintptr_t)job; }
static AVFormatContext *mxh_format(uint64_t job) { return mxh_reader(job)->s; }
static MXFContext *mxh_context(uint64_t job) { return mxh_format(job)->priv_data; }
static AVIOContext *mxh_io(uint64_t job) { return mxh_format(job)->pb; }

#define MXH_VALUE(name, expr) \
    bool ff_vive_mxf_header_##name(uint64_t job, uint64_t *out) { *out = (expr); return true; }
#define MXH_STORE(name, expr) \
    bool ff_vive_mxf_header_##name(uint64_t job, uint64_t value) { expr; return true; }

MXH_VALUE(tell, avio_tell(mxh_io(job)))
MXH_VALUE(eof, avio_feof(mxh_io(job)))
MXH_VALUE(size, avio_size(mxh_io(job)))
MXH_VALUE(seekable, mxh_io(job)->seekable & AVIO_SEEKABLE_NORMAL)
MXH_VALUE(read16, avio_rb16(mxh_io(job)))
MXH_VALUE(read32, avio_rb32(mxh_io(job)))
MXH_VALUE(read64, avio_rb64(mxh_io(job)))
MXH_VALUE(invalid, AVERROR_INVALIDDATA)
MXH_VALUE(backward, mxh_context(job)->parsing_backward)
MXH_VALUE(run_in, mxh_context(job)->run_in)
MXH_VALUE(forward_end, mxh_context(job)->last_forward_tell)
MXH_VALUE(footer, mxh_context(job)->footer_partition)
MXH_VALUE(parts, mxh_context(job)->partitions_count)
MXH_VALUE(streams, mxh_format(job)->nb_streams)
MXH_VALUE(sync, mxf_read_sync(mxh_io(job), mxf_header_partition_pack_key, 14))
MXH_VALUE(structure, mxf_parse_structural_metadata(mxh_context(job)))
MXH_VALUE(indexes, mxf_compute_index_tables(mxh_context(job)))

MXH_STORE(skip, avio_skip(mxh_io(job), value))
MXH_STORE(set_run_in, mxh_context(job)->run_in = value)
MXH_STORE(mark_end, mxh_context(job)->last_forward_tell = value)
MXH_STORE(set_footer, mxh_context(job)->footer_partition = value)
MXH_STORE(repair, mxf_handle_missing_index_segment(mxh_context(job), mxh_format(job)->streams[value]))
MXH_STORE(units, mxf_compute_edit_units_per_packet(mxh_context(job), mxh_format(job)->streams[value]))
#undef MXH_VALUE
#undef MXH_STORE

bool ff_vive_mxf_header_seek(uint64_t job, uint64_t pos, uint64_t *out)
{
    *out = avio_seek(mxh_io(job), pos, SEEK_SET);
    return true;
}

bool ff_vive_mxf_header_attach(uint64_t job)
{
    mxh_context(job)->fc = mxh_format(job);
    return true;
}

bool ff_vive_mxf_header_set_backward(uint64_t job)
{
    mxh_context(job)->parsing_backward = 1;
    return true;
}

bool ff_vive_mxf_header_clear_current(uint64_t job)
{
    mxh_context(job)->current_partition = NULL;
    return true;
}

bool ff_vive_mxf_header_save_packet(uint64_t job)
{
    mxh_context(job)->current_partition->first_essence_klv = mxh_reader(job)->packet;
    return true;
}

bool ff_vive_mxf_header_current(uint64_t job, uint64_t *yes, uint64_t *prev,
                                uint64_t *here, uint64_t *first)
{
    const MXFPartition *part = mxh_context(job)->current_partition;
    *yes = !!part;
    *prev = part ? part->previous_partition : 0;
    *here = part ? part->pack_ofs : 0;
    *first = part ? part->first_essence_klv.offset : 0;
    return true;
}

bool ff_vive_mxf_header_packet(uint64_t job, uint64_t *status, uint64_t *hi,
                               uint64_t *lo, uint64_t *offset, uint64_t *size, uint64_t *next)
{
    KLVPacket *klv = &mxh_reader(job)->packet;
    *status = klv_read_packet(mxh_context(job), klv, mxh_io(job));
    *hi = AV_RB64(klv->key);
    *lo = AV_RB64(klv->key + 8);
    *offset = klv->offset;
    *size = klv->length;
    *next = klv->next_klv;
    return true;
}

bool ff_vive_mxf_header_meta_alloc(uint64_t job, uint64_t *status)
{
    MXFHeaderReader *r = mxh_reader(job);
    r->meta = av_mallocz(r->entry->ctx_size);
    *status = r->meta ? 0 : AVERROR(ENOMEM);
    return true;
}

bool ff_vive_mxf_header_meta_score(uint64_t job)
{
    mxh_reader(job)->meta->partition_score = partition_score(mxh_context(job)->current_partition);
    return true;
}

bool ff_vive_mxf_header_meta_descriptor(uint64_t job)
{
    MXFDescriptor *desc = (MXFDescriptor *)mxh_reader(job)->meta;
    desc->pix_fmt = AV_PIX_FMT_NONE;
    desc->duration = AV_NOPTS_VALUE;
    return true;
}

bool ff_vive_mxf_header_meta_free(uint64_t job)
{
    MXFHeaderReader *r = mxh_reader(job);
    mxf_free_metadataset(&r->meta, r->entry->type);
    return true;
}

bool ff_vive_mxf_header_meta_save(uint64_t job, uint64_t *status)
{
    MXFHeaderReader *r = mxh_reader(job);
    *status = mxf_add_metadata_set(mxh_context(job), &r->meta, r->entry->type);
    return true;
}

bool ff_vive_mxf_header_meta_uid(uint64_t job)
{
    avio_read(mxh_io(job), mxh_reader(job)->meta->uid, 16);
    return true;
}

bool ff_vive_mxf_header_primer_uid(uint64_t job, uint64_t index)
{
    MXFHeaderReader *r = mxh_reader(job);
    const uint8_t *tag = mxh_context(job)->local_tags + index * 18;
    memcpy(r->tag_uid, tag + 2, sizeof(UID));
    av_log(r->s, AV_LOG_TRACE, "local tag %#04x\n", AV_RB16(tag));
    PRINT_KEY(r->s, "uid", r->tag_uid);
    return true;
}

bool ff_vive_mxf_header_clear_uid(uint64_t job)
{
    memset(mxh_reader(job)->tag_uid, 0, sizeof(UID));
    return true;
}

bool ff_vive_mxf_header_local_item(uint64_t job, uint64_t tag, uint64_t size, uint64_t *status)
{
    MXFHeaderReader *r = mxh_reader(job);
    void *ctx = r->entry->ctx_size ? (void *)r->meta : (void *)mxh_context(job);
    *status = r->entry->read(ctx, r->s->pb, tag, size, r->tag_uid, -1);
    return true;
}

bool ff_vive_mxf_header_raw_item(uint64_t job, uint64_t *status)
{
    MXFHeaderReader *r = mxh_reader(job);
    KLVPacket *p = &r->packet;
    *status = r->entry->read(mxh_context(job), r->s->pb, 0, p->length, p->key, p->offset);
    return true;
}

static bool mxh_item(uint64_t job, const MXFMetadataReadTableEntry *entry, uint64_t *status)
{
    MXFHeaderReader *r = mxh_reader(job);
    MXFContext *mxf = mxh_context(job);
    const KLVPacket *p = &r->packet;
    if (!entry->read) {
        avio_skip(r->s->pb, p->length);
        *status = 0;
        return true;
    }
    r->entry = entry;
    return vive_mxf_header_item(job, p->key[5], p->offset, p->length, !!entry->ctx_size,
                                entry->type == Descriptor || entry->type == MultipleDescriptor,
                                mxf->local_tags, (size_t)mxf->local_tags_count * 18, status);
}

bool ff_vive_mxf_header_read_partition(uint64_t job, uint64_t *status)
{
    static const MXFMetadataReadTableEntry partition = { .read = mxf_read_partition_pack };
    return mxh_item(job, &partition, status);
}

bool ff_vive_mxf_header_read_entry(uint64_t job, uint64_t index, uint64_t *status)
{
    return mxh_item(job, &mxf_metadata_read_table[index], status);
}

bool ff_vive_mxf_header_index_info(uint64_t job, uint64_t *count, uint64_t *first,
                                   uint64_t *atom, uint64_t *strict)
{
    MXFContext *mxf = mxh_context(job);
    *count = mxf->nb_index_tables;
    *first = *count ? mxf->index_tables[0].index_sid : 0;
    *atom = mxf->op == OPAtom;
    *strict = !!(mxh_format(job)->error_recognition & AV_EF_EXPLODE);
    return true;
}

bool ff_vive_mxf_header_track(uint64_t job, uint64_t index, uint64_t *present,
                              uint64_t *sid, uint64_t *wrapping)
{
    MXFTrack *track = mxh_format(job)->streams[index]->priv_data;
    *present = !!track;
    *sid = track ? track->body_sid : 0;
    *wrapping = !track || track->wrapping == UnknownWrapped ? 0 : track->wrapping == ClipWrapped ? 2 : 1;
    return true;
}

bool ff_vive_mxf_header_part(uint64_t job, uint64_t index, uint64_t *sid,
                             uint64_t *offset, uint64_t *next, uint64_t *size, uint64_t *length)
{
    MXFPartition *part = &mxh_context(job)->partitions[index];
    *sid = part->body_sid;
    *offset = part->first_essence_klv.offset;
    *next = part->first_essence_klv.next_klv;
    *size = part->first_essence_klv.length;
    *length = part->essence_length;
    return true;
}

bool ff_vive_mxf_header_part_pos(uint64_t job, uint64_t index, uint64_t *pos)
{
    *pos = mxh_context(job)->partitions[index].pack_ofs;
    return true;
}

bool ff_vive_mxf_header_extent(uint64_t job, uint64_t index, uint64_t offset, uint64_t size)
{
    MXFPartition *part = &mxh_context(job)->partitions[index];
    part->essence_offset = offset;
    part->essence_length = size;
    return true;
}

static int mxf_read_header(AVFormatContext *s)
{
    MXFHeaderReader reader = { .s = s };
    uint64_t rc;
    if (!vive_mxf_header_open((uintptr_t)&reader, RUN_IN_MAX, (const uint8_t *)mxf_metadata_read_table,
                              sizeof(mxf_metadata_read_table), sizeof(*mxf_metadata_read_table), &rc))
        return AVERROR_BUG;
    return (int)rc;
}


bool ff_vive_mxf_header_note(uint64_t job, uint64_t event, uint64_t a, uint64_t b)
{
    AVFormatContext *s = mxh_format(job);
    KLVPacket *p = &mxh_reader(job)->packet;
    switch (event) {
    case 0: av_log(s, AV_LOG_TRACE, "local tag %#04x size %d\n", (unsigned)a, (int)b); break;
    case 1: av_log(s, AV_LOG_ERROR, "local tag %#04x with 0 size\n", (unsigned)a); break;
    case 2: av_log(s, AV_LOG_ERROR, "local tag %#04x extends past end of local set @ %#"PRIx64"\n", (unsigned)a, b); break;
    case 3: av_log(s, AV_LOG_ERROR, "read past end of KLV @ %#"PRIx64"\n", a); break;
    case 4: av_log(s, AV_LOG_ERROR, "error reading header metadata\n"); break;
    case 5: av_log(s, AV_LOG_TRACE, "seeking to previous partition\n"); break;
    case 6: av_log(s, AV_LOG_ERROR, "failed to read PartitionPack KLV\n"); break;
    case 7: av_log(s, AV_LOG_ERROR, "PreviousPartition @ %"PRIx64" isn't a PartitionPack\n", a); break;
    case 8: av_log(s, AV_LOG_ERROR, "PreviousPartition for PartitionPack @ %"PRIx64" indirectly points to itself\n", a); break;
    case 9: av_log(s, AV_LOG_TRACE, "no FooterPartition\n"); break;
    case 10: av_log(s, AV_LOG_TRACE, "seeking to FooterPartition\n"); break;
    case 11: av_log(s, AV_LOG_INFO, "file is not seekable - not parsing FooterPartition\n"); break;
    case 12: av_log(s, AV_LOG_ERROR, "failed to seek to FooterPartition @ 0x%"PRIx64" (%"PRId64") - partial file?\n", a, (int64_t)b); break;
    case 13: av_log(s, AV_LOG_VERBOSE, "Dark key " PRIxUID "\n", UID_ARG(p->key)); break;
    case 14: av_log(s, AV_LOG_WARNING, "Invalid RIP KLV length\n"); break;
    case 15: av_log(s, AV_LOG_WARNING, "bad FooterPartition in RIP - ignoring\n"); break;
    case 16: av_log(s, AV_LOG_ERROR, "partition %i: bad ThisPartition = %"PRIX64"\n", (int)a, b); break;
    case 17: av_log(s, AV_LOG_ERROR, "could not find header partition pack key\n"); break;
    case 18: av_log(s, AV_LOG_WARNING, "data after the RandomIndexPack, assuming end of file\n"); break;
    case 19:
        PRINT_KEY(s, "read header", p->key);
        av_log(s, AV_LOG_TRACE, "size %"PRIu64" offset %#"PRIx64"\n", a, b);
        break;
    case 20: av_log(s, AV_LOG_ERROR, "found essence prior to first PartitionPack\n"); break;
    case 21: av_log(s, AV_LOG_ERROR, "no essence\n"); break;
    case 22: av_log(s, AV_LOG_INFO, "got %i index tables - only the first one (IndexSID %i) will be used\n", (int)a, (int)b); break;
    case 23: av_log(s, AV_LOG_ERROR, "cannot demux OPAtom without an index\n"); break;
    }
    return true;
}

