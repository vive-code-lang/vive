/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavdevice/v4l2-common.h"
#include "libavdevice/avdevice.h"
#include "libavformat/demux.h"
#include <dirent.h>
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FAKE_FD = 3045 };
static const char *const entries[] = {"null","video2","mic","radiology","radio0","v4l-subdev0","vbi3","v4l-subdev1",NULL};
static unsigned int ix,opened,closed,queries;
static int failure, node_caps, directory_marker;
static DIR *const directory=(void *)&directory_marker;
static struct dirent entry;

static void require(int b,const char *msg) { if (!b) { fprintf(stderr,"V4 enumeration: %s\n",msg); exit(1); } }
DIR *__wrap_opendir(const char *name)
{
    require(!strcmp(name,"/dev"),"synthetic device directory");
    if (failure==1) { errno=ENOENT; return NULL; }
    ix=0;
    return directory;
}
struct dirent *__wrap_readdir(DIR *dir)
{
    require(dir==directory,"synthetic directory iterator");
    if (!entries[ix]) return NULL;
    strcpy(entry.d_name,entries[ix++]);
    return &entry;
}
struct dirent *__wrap_readdir64(DIR *dir) { return __wrap_readdir(dir); }
int __wrap_closedir(DIR *dir) { require(dir==directory,"synthetic directory release"); return 0; }

int __wrap_open(const char *path,int flags,...)
{
    require(ix && !strcmp(path+5,entries[ix-1]) && !strncmp(path,"/dev/",5),"virtual device open");
    if (!strcmp(path,"/dev/vbi3")) { errno=EACCES; return -1; }
    queries=0; opened++;
    return FAKE_FD;
}
int __wrap_open64(const char *path,int flags,...) { return __wrap_open(path,flags); }
int __real_close(int);
int __wrap_close(int fd)
{
    if (fd!=FAKE_FD) return __real_close(fd);
    closed++;return 0;
}
int __wrap_ioctl(int fd,unsigned long request,...)
{
    require(fd==FAKE_FD && request==VIDIOC_QUERYCAP,"virtual capability probe");
    va_list args;va_start(args,request);struct v4l2_capability *cap=va_arg(args,struct v4l2_capability *);va_end(args);
    if (++queries==2 && failure==2 && !strcmp(entries[ix-1],"radio0")) { errno=EIO; return -1; }
    memset(cap,0,sizeof(*cap));
    cap->capabilities=V4L2_CAP_VIDEO_CAPTURE | V4L2_CAP_STREAMING;
    if (!strcmp(entries[ix-1],"v4l-subdev1")) cap->capabilities=V4L2_CAP_VIDEO_OUTPUT;
    if (node_caps && !strcmp(entries[ix-1],"radio0")) {
        cap->capabilities |= V4L2_CAP_DEVICE_CAPS;
        cap->device_caps = V4L2_CAP_VIDEO_OUTPUT | V4L2_CAP_STREAMING;
    }
    snprintf((char*)cap->card,sizeof(cap->card),"fake-%s",entries[ix-1]);
    return 0;
}
static void sources(const AVInputFormat *d,int fail,int node,int want)
{
    failure=fail;node_caps=node;
    AVDeviceInfoList *list=NULL;
    int n=avdevice_list_input_sources(d,NULL,NULL,&list);
    require(n==want,"source count/error");
    if (want<0) require(!list,"list freed on error");
    else {
        require(list->default_device==-1,"no default selected");
        for (int i=0;i<n;i++) printf("%s %s\n",list->devices[i]->device_name,list->devices[i]->device_description);
        avdevice_free_list_devices(&list);
    }
    require(opened==closed,"all virtual descriptors closed");
    printf("sources %d\n",n);
}
int main(int argc,char **argv)
{
    if(argc!=2)return 2;
    avdevice_register_all();
    const AVInputFormat *d=av_find_input_format("v4l2");
    const char *paths[]={"/dev/video0","/dev/video","/dev/vide","/dev/vbi3","/tmp/video",""};
    for (unsigned i=0;i<sizeof(paths)/sizeof(*paths);i++) {
        AVProbeData pd={.filename=paths[i]};
        int score=ffifmt(d)->read_probe(&pd);
        require(score == (i<2 ? 99 : 0),"path probe");
        printf("%s %d\n",paths[i],score);
    }
    if(!strcmp(argv[1],"extended")) sources(d,0,1,3);
    else { sources(d,0,0,4); sources(d,1,0,AVERROR(ENOENT)); sources(d,2,0,AVERROR(EIO)); }
    return 0;
}
