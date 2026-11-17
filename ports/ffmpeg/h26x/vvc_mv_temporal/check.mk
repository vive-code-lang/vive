vmt_client := $(dir $(lastword $(MAKEFILE_LIST)))check.c

vvc-mv-temporal-client: $(vmt_client) $(SRC_PATH)/libavcodec/vvc/mvs.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$<" -o vvc-mv-temporal-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-mv-temporal-client.o $(FF_EXTRALIBS))
