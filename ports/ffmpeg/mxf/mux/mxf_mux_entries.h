/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void mux_rewrite(AVIOContext *pb, int64_t pos);
static void mux_edit_size(AVFormatContext *s);
static void mux_d10(AVFormatContext *s, AVStream *st, AVPacket *pkt);
static void mux_system(AVFormatContext *s);
static void mux_random_index(AVFormatContext *s);
static int mux_index(AVFormatContext *s);
static int mux_write_short_ber(AVIOContext *pb, uint64_t len);
static void mux_write_ber4(AVIOContext *pb, int len);
static void mux_write_ber9(AVIOContext *pb, uint64_t len);
static int mux_partition(AVFormatContext *s, int bodysid,
                                int indexsid,
                                const uint8_t *key, int write_metadata);
static int mux_atom_body(AVFormatContext *s);
static int mux_footer(AVFormatContext *s);
static int mux_packet(AVFormatContext *s, AVPacket *pkt);
static int mux_bitstream(AVFormatContext *s, AVStream *st, const AVPacket *pkt);
static int mux_compare(AVFormatContext *s, const AVPacket *next,
                                                      const AVPacket *pkt);
static int mux_interleave(AVFormatContext *s, AVPacket *pkt,
                          int flush, int has_packet);
static void mux_deinit(AVFormatContext *s);
static uint64_t mux_timestamp(int64_t timestamp64);
static void mux_gen_umid(AVFormatContext *s);
static int mux_timecode(AVFormatContext *s, AVStream *st, AVRational tbc);
static enum AVChromaLocation mux_chroma(AVFormatContext *s, AVStream *st);
static int mux_init(AVFormatContext *s);
static void mux_primer(AVFormatContext *s);
static void mux_local_tag(AVFormatContext *s, int size, int tag);
static int mux_essence_index(enum AVCodecID id);
static const MXFCodecUL * mux_codec_ul(const MXFCodecUL *uls, int id);
static void mux_refs(AVIOContext *pb, int ref_count);
static void mux_containers(AVFormatContext *s);
static int mux_header_metadata(AVFormatContext *s);
static void mux_set_id(AVIOContext *pb, enum MXFMetadataSetType type, int value);
static void mux_material_id(AVFormatContext *s, int type);
