/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct ViveDemuxIstgParseTileGrid {
    const OptionsContext *o;
    Demuxer *d;
    InputStreamGroup *istg;
    InputFile *f;
    AVFormatContext *ic;
    AVStreamGroup *stg;
    const AVStreamGroupTileGrid *tg;
    OutputFilterOptions opts;
    AVBPrint bp;
    char *graph_str;
    int autorotate;
    const char *apply_cropping;
    int ret;
    char *p;
    int crop;
    int i;
    int i_2;
    int i_3;
    const AVPacketSideData *sd;
} ViveDemuxIstgParseTileGrid;

typedef struct ViveDemuxIstgAdd {
    const OptionsContext *o;
    Demuxer *d;
    AVStreamGroup *stg;
    DemuxStreamGroup *dsg;
    InputStreamGroup *istg;
    int ret;
} ViveDemuxIstgAdd;

typedef struct ViveDemuxDemuxStreamGroupAlloc {
    Demuxer *d;
    AVStreamGroup *stg;
    InputFile *f;
    DemuxStreamGroup *dsg;
} ViveDemuxDemuxStreamGroupAlloc;
