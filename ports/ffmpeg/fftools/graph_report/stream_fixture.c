/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include FFTOOLS_FIXTURE_UNIT

int main(void)
{
    static const char *const urls[] = {
        ".config", "dir/.config", "dir/.name.ext", "dir/file.", "x.tar.zst?token=bad.ext",
        "a.b/file", "dir\\clip.X#fragment.bad", "live?clip.mp4", "#fragment.json"
    };
    InputFile inputs[FF_ARRAY_ELEMS(urls)] = {0};
    InputFile *input_files[FF_ARRAY_ELEMS(urls)];
    AVFormatContext contexts[FF_ARRAY_ELEMS(urls)] = {0};
    const AVInputFormat *input_format = av_find_input_format("data");
    for (int i = 0; i < FF_ARRAY_ELEMS(urls); i++) {
        contexts[i].url = (char *)urls[i];
        contexts[i].iformat = input_format;
        inputs[i].index = i;
        inputs[i].ctx = &contexts[i];
        input_files[i] = &inputs[i];
    }

    char codec_name[321];
    for (int i = 0; i < sizeof(codec_name) - 1; i++)
        codec_name[i] = "ab-Z9"[i % 5];
    codec_name[sizeof(codec_name) - 1] = 0;
    AVCodec codec = { .name = codec_name };
    Decoder decoder = {0};
    AVCodecParameters parameters[] = {
        { .codec_type = AVMEDIA_TYPE_VIDEO },
        { .codec_type = AVMEDIA_TYPE_ATTACHMENT },
        { .codec_type = AVMEDIA_TYPE_DATA },
        { .codec_type = AVMEDIA_TYPE_AUDIO },
        { .codec_type = AVMEDIA_TYPE_AUDIO, .codec_id = AV_CODEC_ID_PCM_S16LE }
    };
    InputStream streams[FF_ARRAY_ELEMS(parameters)] = {0};
    InputStream *input_streams[FF_ARRAY_ELEMS(parameters)];
    for (int i = 0; i < FF_ARRAY_ELEMS(parameters); i++) {
        streams[i].par = &parameters[i];
        streams[i].file = &inputs[1];
        streams[i].index = i;
        input_streams[i] = &streams[i];
    }
    streams[0].dec = &codec;
    streams[0].decoder = &decoder;
    inputs[1].streams = input_streams;
    inputs[1].nb_streams = FF_ARRAY_ELEMS(parameters);

    AVFormatContext output_context = { .oformat = av_guess_format("null", NULL, NULL) };
    Muxer mux = { .fc = &output_context };
    AVStream unknown = { .codecpar = &parameters[3] };
    OutputStream copied = { .type = AVMEDIA_TYPE_AUDIO, .st = &unknown, .ist = &streams[4] };
    OutputStream *output_streams[] = { &copied };
    OutputFile *output_files[] = { &mux.of };
    mux.of.streams = output_streams;
    mux.of.nb_streams = 1;
    mux.of.url = "out/odd.Ext#ignored";

    char target[] = "-";
    print_graphs_file = target;
    return print_filtergraphs(NULL, 0, input_files, FF_ARRAY_ELEMS(input_files), output_files, 1);
}
