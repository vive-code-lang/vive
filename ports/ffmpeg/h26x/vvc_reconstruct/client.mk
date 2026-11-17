vvc_reconstruct_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc_reconstruct_stubs := -Dff_vvc_decode_neighbour=observe_neighbours -Dff_vvc_set_neighbour_available=observe_available -Dff_vvc_predict_ciip=observe_ciip -Dff_vvc_ctu_free_cus=observe_free
vvc_stock_renames := -Dff_vvc_reconstruct=stock_reconstruct -Dff_vvc_palette_derive_scale=stock_palette_scale

vvc-reconstruct-client: $(vvc_reconstruct_client) $(STOCK_SOURCE)/libavcodec/vvc/intra.c $(SRC_PATH)/libavcodec/vvc/intra.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vvc_reconstruct_stubs) $(vvc_stock_renames) -c "$(STOCK_SOURCE)/libavcodec/vvc/intra.c" -o vvc-reconstruct-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" $(vvc_reconstruct_stubs) -c "$(SRC_PATH)/libavcodec/vvc/intra.c" -o vvc-reconstruct-candidate.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-reconstruct-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-reconstruct-stock.o vvc-reconstruct-candidate.o vvc-reconstruct-client.o $(FF_EXTRALIBS))
