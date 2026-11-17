rcv_client_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c

rcv-client: $(rcv_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o rcv-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) rcv-client.o $(FF_EXTRALIBS))
