/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_amqp.h>
typedef struct AMQPJob {
    URLContext *h;
    AMQPContext *s;
    const char *host,*user,*password,*vhost;
    char queue[STR_LEN];
    amqp_bytes_t queue_name;
    amqp_envelope_t message;
} AMQPJob;
bool ff_vive_amqp_prepare(uint64_t ref)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;j->h->is_streamed=1;j->h->max_packet_size=j->s->pkt_size;return true;
}
bool ff_vive_amqp_note(uint64_t ref,uint64_t event,uint64_t code)
{
    URLContext *h=((AMQPJob *)(uintptr_t)ref)->h;
    static const char *const msgs[]={"Invalid hostname/port","Error creating connection","Error creating socket",NULL,"Error login","Error set channel","Queue declare error","Queue bind error","Set consume error"};
    if(event==3||event==9)av_log(h,AV_LOG_ERROR,"%s: %s\n",event==3?"Error connecting to server":"Error publish",amqp_error_string2((int)code));
    else av_log(h,AV_LOG_ERROR,"%s\n",msgs[event]);return true;
}
bool ff_vive_amqp_socket_open(uint64_t ref,uint64_t port,uint64_t timeout,uint64_t *result)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;
    struct timeval tv={.tv_sec=timeout/1000000,.tv_usec=timeout%1000000};
    j->s->connection_timeout=timeout;
    *result=amqp_socket_open_noblock(j->s->socket,j->host,port,&tv);
    return true;
}
bool ff_vive_amqp_session(uint64_t ref,uint64_t step,uint64_t *okay)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;AMQPContext *s=j->s;amqp_rpc_reply_t reply;
    switch(step){
    case 0:*okay=(s->conn=amqp_new_connection())!=NULL;return true;
    case 1:*okay=(s->socket=amqp_tcp_socket_new(s->conn))!=NULL;return true;
    case 2:reply=amqp_login(s->conn,j->vhost,0,s->pkt_size,0,AMQP_SASL_METHOD_PLAIN,j->user,j->password);break;
    case 3:amqp_channel_open(s->conn,DEFAULT_CHANNEL);reply=amqp_get_rpc_reply(s->conn);break;
    case 4:{
        amqp_queue_declare_ok_t *r=amqp_queue_declare(s->conn,DEFAULT_CHANNEL,amqp_empty_bytes,0,0,0,1,amqp_empty_table);
        reply=amqp_get_rpc_reply(s->conn);
        if(!r){*okay=0;return true;}
        j->queue_name.bytes=j->queue;j->queue_name.len=FFMIN(r->queue.len,sizeof(j->queue));
        memcpy(j->queue,r->queue.bytes,j->queue_name.len);break;
    }
    case 5:
        amqp_queue_bind(s->conn,DEFAULT_CHANNEL,j->queue_name,amqp_cstring_bytes(s->exchange),amqp_cstring_bytes(s->routing_key),amqp_empty_table);
        reply=amqp_get_rpc_reply(s->conn);break;
    default:
        amqp_basic_consume(s->conn,DEFAULT_CHANNEL,j->queue_name,amqp_empty_bytes,0,1,0,amqp_empty_table);
        reply=amqp_get_rpc_reply(s->conn);break;
    }
    *okay=reply.reply_type==AMQP_RESPONSE_NORMAL;return true;
}
bool ff_vive_amqp_close_broker(uint64_t ref,uint64_t level,uint64_t reason)
{
    AMQPContext *s=((AMQPJob *)(uintptr_t)ref)->s;
    if(level==3)amqp_channel_close(s->conn,DEFAULT_CHANNEL,reason);
    else if(level==2)amqp_connection_close(s->conn,reason);
    else amqp_destroy_connection(s->conn);
    return true;
}
bool ff_vive_amqp_wait(uint64_t ref,uint64_t write,uint64_t *result)
{
    AMQPJob*j=(AMQPJob *)(uintptr_t)ref;
    *result=ff_network_wait_fd_timeout(amqp_socket_get_sockfd(j->s->socket),write,j->h->rw_timeout,&j->h->interrupt_callback);
    return true;
}
bool ff_vive_amqp_publish(uint64_t ref,const uint8_t *src,size_t n,const uint8_t *type,size_t tn,uint64_t *result)
{
    AMQPContext *s=((AMQPJob *)(uintptr_t)ref)->s;
    amqp_basic_properties_t props={0};
    props._flags=AMQP_BASIC_CONTENT_TYPE_FLAG|AMQP_BASIC_DELIVERY_MODE_FLAG;
    props.content_type=(amqp_bytes_t){tn,(void *)type};props.delivery_mode=s->delivery_mode;
    *result=amqp_basic_publish(s->conn,DEFAULT_CHANNEL,amqp_cstring_bytes(s->exchange),amqp_cstring_bytes(s->routing_key),0,0,&props,(amqp_bytes_t){n,(void *)src});
    return true;
}
bool ff_vive_amqp_buffered(uint64_t ref,uint64_t *yes)
{
    amqp_connection_state_t c=((AMQPJob *)(uintptr_t)ref)->s->conn;
    *yes=amqp_frames_enqueued(c)||amqp_data_in_buffer(c);
    return true;
}
bool ff_vive_amqp_envelope(uint64_t ref,uint64_t *okay,uint64_t *size)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;
    amqp_maybe_release_buffers(j->s->conn);
    amqp_rpc_reply_t result=amqp_consume_message(j->s->conn,&j->message,NULL,0);
    *okay=result.reply_type==AMQP_RESPONSE_NORMAL;*size=*okay?j->message.message.body.len:0;
    return true;
}
bool ff_vive_amqp_take(uint64_t ref,uint8_t *dst,size_t n)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;
    if(n)memcpy(dst,j->message.message.body.bytes,n);amqp_destroy_envelope(&j->message);return true;
}
bool ff_vive_amqp_overflow(uint64_t ref,uint64_t width)
{
    AMQPJob *j=(AMQPJob *)(uintptr_t)ref;j->s->pkt_size_overflow=width;
    av_log(j->h,AV_LOG_WARNING,"Message exceeds space in the buffer. Message will be truncated. Setting -pkt_size %d may resolve this issue.\n",j->s->pkt_size_overflow);return true;
}
static int amqp_proto_open(URLContext *h,const char *uri,int flags)
{
    AMQPContext *s=h->priv_data;
    char host[STR_LEN],credentials[STR_LEN],path[STR_LEN];uint8_t user[STR_LEN],password[STR_LEN],vhost[STR_LEN];
    int port;uint64_t result;
    av_url_split(NULL,0,credentials,sizeof(credentials),host,sizeof(host),&port,path,sizeof(path),uri);
    if(!vive_amqp_address((const uint8_t *)credentials,strlen(credentials),(const uint8_t *)path,strlen(path),
                          user,sizeof(user),password,sizeof(password),vhost,sizeof(vhost)))return AVERROR_BUG;
    AMQPJob j={.h=h,.s=s,.host=host,.user=(const char *)user,.password=(const char *)password,.vhost=(const char *)vhost};
    return vive_amqp_open((uintptr_t)&j,host[0]!=0,port,flags,s->connection_timeout,h->rw_timeout,AVERROR(EINVAL),AVERROR_EXTERNAL,
                          AMQP_ACCESS_REFUSED,AMQP_CHANNEL_ERROR,AMQP_INTERNAL_ERROR,&result)?(int)result:AVERROR_BUG;
}
static int amqp_proto_write(URLContext *h,const unsigned char *src,int n)
{
    AMQPJob j={.h=h,.s=h->priv_data};uint64_t result;
    return vive_amqp_write((uintptr_t)&j,src,n,AVERROR_EXTERNAL,&result)?(int)result:AVERROR_BUG;
}
static int amqp_proto_read(URLContext *h,unsigned char *dst,int n)
{
    AMQPJob j={.h=h,.s=h->priv_data};uint64_t result;
    return vive_amqp_read((uintptr_t)&j,dst,n,j.s->pkt_size_overflow,AVERROR_EXTERNAL,&result)?(int)result:AVERROR_BUG;
}
static int amqp_proto_close(URLContext *h)
{
    AMQPJob j={.h=h,.s=h->priv_data};
    return vive_amqp_close((uintptr_t)&j,3,AMQP_REPLY_SUCCESS)?0:AVERROR_BUG;
}
