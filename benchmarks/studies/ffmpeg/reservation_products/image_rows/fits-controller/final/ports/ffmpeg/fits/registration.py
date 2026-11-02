"""Use the checked FITS tables for FFmpeg's static registrations and option defaults."""
from upstream.registration import c_string, checked_tables


def write_registration(output, native, source):
    tables = {name: words for name, _, words in checked_tables(native, source)}
    media, codec, encoder, decoder, flags, streams, audio, subtitle = tables['fits_registration']
    formats = ', '.join(str(word & 255) for word in tables['fits_layout'])
    name, title, blank, blank_help, rate, rate_help, rate_default = (
        c_string(tables['fits_' + field]) for field in
        ('name', 'title', 'blank_name', 'blank_help', 'rate_name', 'rate_help', 'rate_default'))
    default, minimum, maximum, options = tables['fits_blank_option']
    lower, upper, rate_flags = tables['fits_rate_option']
    codec_fields = f'.p.name = {name}, .p.type = {media}, .p.id = {codec}, CODEC_LONG_NAME({title})'
    format_fields = f'.p.name = {name}, .p.long_name = NULL_IF_CONFIG_SMALL({title}), .p.flags = {flags}'
    decoder_class = c_string(tables['fits_decoder_class'])
    demuxer_class = c_string(tables['fits_demuxer_class'])
    decoder_category, demuxer_category = tables['fits_class_categories']
    record, = tables['fits_record_size']
    output.write_text(
        f'#define VIVE_FITS_RECORD_BYTES {record}\n'
        f'#define VIVE_FITS_ENCODER_FIELDS {codec_fields}, .p.capabilities = {encoder}, CODEC_PIXFMTS({formats})\n'
        f'#define VIVE_FITS_DECODER_FIELDS {codec_fields}, .p.capabilities = {decoder}\n'
        f'#define VIVE_FITS_MUX_FIELDS {format_fields}, .p.extensions = {name}, .p.video_codec = {codec}, '
        f'.p.audio_codec = {audio}, .p.subtitle_codec = {subtitle}, .flags_internal = {streams}\n'
        f'#define VIVE_FITS_DEMUX_FIELDS {format_fields}\n'
        f'#define VIVE_FITS_DECODER_CLASS_FIELDS .class_name = {decoder_class}, .category = {decoder_category}\n'
        f'#define VIVE_FITS_DEMUX_CLASS_FIELDS .class_name = {demuxer_class}, .category = {demuxer_category}\n'
        f'#define VIVE_FITS_BLANK_OPTION {{ {blank}, {blank_help}, offsetof(FITSContext, blank_val), '
        f'AV_OPT_TYPE_INT, {{ .i64 = {default} }}, {minimum}, {maximum}, {options} }}\n'
        f'#define VIVE_FITS_RATE_OPTION {{ {rate}, {rate_help}, offsetof(FITSContext, framerate), '
        f'AV_OPT_TYPE_VIDEO_RATE, {{ .str = {rate_default} }}, {lower}, {upper}, {rate_flags} }}\n')
