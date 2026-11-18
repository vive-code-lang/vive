/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct { AVDeviceInfoList *list;void **hints;char *name,*descr,*io; } ALSAHints;
static ALSAHints *ald_hints(uint64_t h) {return (void *)(uintptr_t)h;}
bool ff_ald_hints(uint64_t h,uint64_t *ok) {*ok=snd_device_name_hint(-1,"pcm",&ald_hints(h)->hints)>=0;return true;}
bool ff_ald_hint(uint64_t h,uint64_t i,uint64_t *exists,uint64_t *named,uint64_t *io)
{
    ALSAHints *j=ald_hints(h);void *hint=j->hints[i];
    *exists=hint!=NULL;*named=0;*io=0;
    if (hint) {
        j->name=snd_device_name_get_hint(hint,"NAME");
        j->descr=snd_device_name_get_hint(hint,"DESC");
        j->io=snd_device_name_get_hint(hint,"IOID");
        *named=j->name!=NULL;
        if (j->io) *io=!strcmp(j->io,"Input")?1:!strcmp(j->io,"Output")?2:3;
    }
    return true;
}
bool ff_ald_append(uint64_t h,uint64_t *code)
{
    ALSAHints *j=ald_hints(h);
    const char *description=j->descr?j->descr:j->name;
    uint64_t pos;
    if (!vive_ald_description((const uint8_t*)description,strlen(description),&pos))return false;
    AVDeviceInfo *d=av_mallocz(sizeof(*d));
    *code=AVERROR(ENOMEM);
    if (!d)return true;
    d->device_name=av_strdup(j->name);d->device_description=av_strdup(description+pos);
    if (d->device_name && d->device_description) {
        *code=av_dynarray_add_nofree(&j->list->devices,&j->list->nb_devices,d);
        if (!*code) {
            if (!strcmp(d->device_name,"default"))j->list->default_device=j->list->nb_devices-1;
            return true;
        }
    }
    av_freep(&d->device_name);av_freep(&d->device_description);av_free(d);return true;
}
bool ff_ald_clear(uint64_t h)
{ ALSAHints *j=ald_hints(h);free(j->io);free(j->name);free(j->descr);return true; }
bool ff_ald_release_hints(uint64_t h) {snd_device_name_free_hint(ald_hints(h)->hints);return true;}

int ff_alsa_get_device_list(AVDeviceInfoList *list,snd_pcm_stream_t type)
{
    ALSAHints j={.list=list};uint64_t code;
    return vive_ald_list((uintptr_t)&j,type==SND_PCM_STREAM_PLAYBACK,AVERROR_EXTERNAL,&code) ? (int)code:AVERROR_BUG;
}
