/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <librist/librist.h>
#include "libavformat/url.h"
#include "libavutil/dict.h"
#include "libavutil/log.h"

typedef struct Native {
    struct rist_ctx *ctx;
    struct rist_peer *peer;
    pthread_mutex_t lock;
    pthread_cond_t cond;
    int connected;
} Native;

static void status(void *arg, struct rist_peer *peer, enum rist_connection_status state)
{
    Native *n = arg;
    pthread_mutex_lock(&n->lock);
    if (state == RIST_CONNECTION_ESTABLISHED || state == RIST_CLIENT_CONNECTED)
        n->connected = 1;
    pthread_cond_broadcast(&n->cond);
    pthread_mutex_unlock(&n->lock);
}
static int native_open(Native *n, const char *uri, int write, int profile)
{
    struct rist_peer_config *peer = NULL;
    int ret = write ? rist_sender_create(&n->ctx,profile,0,NULL) : rist_receiver_create(&n->ctx,profile,NULL);
    if (ret) return ret;
    rist_connection_status_callback_set(n->ctx,status,n);
    ret = rist_parse_address2(uri,&peer);
    if (ret == 0) ret = rist_peer_create(n->ctx,&n->peer,peer);
    rist_peer_config_free2(&peer);
    return ret ? ret : rist_start(n->ctx);
}
static int native_read(Native *n, uint8_t *data, int size)
{
    struct rist_data_block *b = NULL;
    int r = rist_receiver_data_read2(n->ctx,&b,100);
    if (r <= 0) return r ? -EIO : -EAGAIN;
    int got = b->payload_len < size ? b->payload_len : size;
    memcpy(data,b->payload,got);
    rist_receiver_data_block_free2(&b);
    return got;
}
int main(int argc,char **argv)
{
    setvbuf(stdout,NULL,_IOLBF,0);
    av_log_set_level(AV_LOG_QUIET);
    int native = !strcmp(argv[1],"native"), write = strchr(argv[2],'w') != NULL, read = strchr(argv[2],'r') != NULL;
    int profile = atoi(argv[4]);
    URLContext *h = NULL;
    Native n = {.lock=PTHREAD_MUTEX_INITIALIZER, .cond=PTHREAD_COND_INITIALIZER};
    int ret;
    if (native) ret = native_open(&n,argv[3],write,profile);
    else {
        AVDictionary *opts = NULL;
        av_dict_set_int(&opts,"rist_profile",profile,0);
        for (int i = 5; i < argc; ++i) {
            char *sep = strchr(argv[i],'='); *sep = 0;
            av_dict_set(&opts,argv[i],sep+1,0);
        }
        ret = ffurl_open_whitelist(&h,argv[3],(write ? AVIO_FLAG_WRITE:0)|(read ? AVIO_FLAG_READ:0),NULL,&opts,NULL,NULL,NULL);
        av_dict_free(&opts);
    }
    printf("open %d %d\n",ret,h ? h->max_packet_size : 0);
    if (ret < 0) return 0;
    char msg[65536];
    uint8_t data[32768];
    while (fgets(msg,sizeof(msg),stdin)) {
        if (msg[0] == 'p') {
            struct timespec deadline;
            clock_gettime(CLOCK_REALTIME,&deadline);
            deadline.tv_sec += 5;
            pthread_mutex_lock(&n.lock);
            int err = 0;
            while (!n.connected && !err)
                err = pthread_cond_timedwait(&n.cond,&n.lock,&deadline);
            pthread_mutex_unlock(&n.lock);
            printf("ready %d\n",n.connected);
        } else if (msg[0] == 'r') {
            int size = atoi(msg+1);
            memset(data,0xa5,sizeof(data));
            int got = native ? native_read(&n,data,size) : h->prot->url_read(h,data,size);
            printf("read %d %02x ",got,data[size]);
            for (int i=0; i<got; ++i) printf("%02x",data[i]);
            putchar('\n');
        } else if (msg[0] == 'w') {
            size_t size = strcspn(msg+1,"\n\r")/2;
            for (size_t i=0;i<size;i++) {
                unsigned value;
                sscanf(msg+1+2*i,"%2x",&value);
                data[i] = value;
            }
            struct rist_data_block block = { .payload=data, .payload_len=size };
            int sent = native ? rist_sender_data_write(n.ctx,&block) : h->prot->url_write(h,data,size);
            printf("write %d\n",sent);
        } else break;
    }
    printf("close %d\n",native ? rist_destroy(n.ctx) : ffurl_closep(&h));
    return 0;
}
