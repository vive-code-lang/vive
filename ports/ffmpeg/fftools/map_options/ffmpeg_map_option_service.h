/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_ffmpeg_map_options.h"
typedef struct {
    OptionsContext *o;
    const char *original, *cursor;
    StreamSpecifier spec;
    ViewSpecifier view;
    StreamMap *map;
    int file;
} FFViveMap;
static FFViveMap *ffmap(uint64_t job) { return (FFViveMap *)(uintptr_t)job; }
bool ffmap_cursor(uint64_t job,uint64_t offset) { FFViveMap *m=ffmap(job);m->cursor=m->original+offset;return true; }
bool ffmap_grow(uint64_t job,uint64_t *status)
{
    FFViveMap *m=ffmap(job);int rc=GROW_ARRAY(m->o->stream_maps,m->o->nb_stream_maps);
    if(rc>=0)m->map=&m->o->stream_maps[m->o->nb_stream_maps-1];*status=(int64_t)rc;return true;
}
bool ffmap_label(uint64_t job,uint64_t *allocated)
{
    FFViveMap *m=ffmap(job);const char *c=m->cursor+1;
    m->map->linklabel=av_get_token(&c,"]");*allocated=!!m->map->linklabel;
    if(*allocated){m->cursor++;m->map->group_index=-1;}return true;
}
bool ffmap_file(uint64_t job,uint64_t *valid)
{
    FFViveMap *m=ffmap(job);char *end;
    m->file=(int)strtol(m->cursor,&end,0);m->cursor=end;*valid=m->file>=0&&m->file<nb_input_files;
    return true;
}
bool ffmap_parse(uint64_t job,uint64_t *status)
{
    FFViveMap *m=ffmap(job);
    int rc=stream_specifier_parse(&m->spec,*m->cursor==':'?m->cursor+1:m->cursor,1,NULL);
    if(rc>=0)m->cursor=m->spec.remainder?m->spec.remainder:"";*status=(int64_t)rc;return true;
}
bool ffmap_view(uint64_t job,uint64_t *status,uint64_t *tail)
{
    FFViveMap *m=ffmap(job);*status=(int64_t)view_specifier_parse(&m->cursor,&m->view);
    *tail=!*m->cursor?0:!strcmp(m->cursor,"?")?1:!strcmp(m->cursor,"]")?2:3;return true;
}
bool ffmap_label_fields(uint64_t job)
{
    FFViveMap *m=ffmap(job);m->map->file_index=m->file;m->map->stream_index=m->spec.idx;
    m->map->group_index=m->spec.stream_list==STREAM_LIST_GROUP_IDX?m->spec.list_id:-1;return true;
}
bool ffmap_count(uint64_t job,uint64_t *count){*count=ffmap(job)->o->nb_stream_maps;return true;}
bool ffmap_streams(uint64_t job,uint64_t *count){*count=input_files[ffmap(job)->file]->nb_streams;return true;}
bool ffmap_old(uint64_t job,uint64_t i,uint64_t *same,uint64_t *idx)
{
    FFViveMap *m=ffmap(job);StreamMap *old=&m->o->stream_maps[i];*same=m->file==old->file_index;*idx=(int64_t)old->stream_index;return true;
}
bool ffmap_match(uint64_t job,uint64_t i,uint64_t *matched)
{
    FFViveMap *m=ffmap(job);AVFormatContext *s=input_files[m->file]->ctx;*matched=stream_specifier_match(&m->spec,s,s->streams[i],NULL);return true;
}
bool ffmap_discard(uint64_t job,uint64_t i,uint64_t *discarded){*discarded=input_files[ffmap(job)->file]->streams[i]->user_set_discard==AVDISCARD_ALL;return true;}
bool ffmap_disable(uint64_t job,uint64_t i){ffmap(job)->o->stream_maps[i].disabled=1;return true;}
bool ffmap_fields(uint64_t job,uint64_t i)
{
    FFViveMap *m=ffmap(job);m->map->file_index=m->file;m->map->stream_index=i;m->map->vs=m->view;
    m->map->group_index=m->spec.stream_list==STREAM_LIST_GROUP_IDX?m->spec.list_id:-1;return true;
}
bool ffmap_message(uint64_t job,uint64_t event)
{
    FFViveMap *m=ffmap(job);
    switch(event){
    case 0:av_log(NULL,AV_LOG_ERROR,"Invalid output link label: %s.\n",m->cursor);break;
    case 1:av_log(NULL,AV_LOG_FATAL,"Invalid input file index: %d.\n",m->file);break;
    case 2:av_log(NULL,AV_LOG_ERROR,"Invalid stream specifier: %s\n",m->cursor);break;
    case 3:av_log(NULL,AV_LOG_ERROR,"Trailing garbage after stream specifier: %s\n",m->cursor);break;
    case 4:av_log(NULL,AV_LOG_VERBOSE,"Stream map '%s' matches no streams; ignoring.\n",m->cursor);break;
    case 5:case 6:av_log(NULL,AV_LOG_FATAL,"Stream map '%s' matches %s streams.\nTo ignore this, add a trailing '?' to the map.\n",m->cursor,event==5?"disabled":"no");break;
    }
    return true;
}
bool ffmap_finish(uint64_t job){stream_specifier_uninit(&ffmap(job)->spec);return true;}
