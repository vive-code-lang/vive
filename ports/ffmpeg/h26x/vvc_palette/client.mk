palette_client := $(dir $(lastword $(MAKEFILE_LIST)))
palette_readers := palette_predictor_run num_signalled_palette_entries new_palette_entries palette_escape_val_present_flag palette_transpose_flag run_copy_flag copy_above_palette_indices_flag palette_idx_idc palette_escape_val cu_qp_delta_abs cu_qp_delta_sign_flag cu_chroma_qp_offset_flag cu_chroma_qp_offset_idx
palette_tape := $(foreach f,$(palette_readers),-Dff_vvc_$(f)=tape_$(f))
palette_public := channel_range coding_tree_unit ctu_free_cus decode_neighbour ep_init_stat_coeff get_qPy set_neighbour_available
palette_stock_names := $(foreach f,$(palette_public),-Dff_vvc_$(f)=palette_stock_$(f))

vvc-palette-client: $(palette_client)client.c $(palette_client)oracle.c $(SRC_PATH)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(palette_tape) $(palette_stock_names) -DPALETTE_DECODE=stock_palette '-DVVC_CTU_SOURCE="$(STOCK_SOURCE)/libavcodec/vvc/ctu.c"' -c "$(palette_client)oracle.c" -o vpl-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" $(palette_tape) -DPALETTE_DECODE=checked_palette '-DVVC_CTU_SOURCE="$(SRC_PATH)/libavcodec/vvc/ctu.c"' -c "$(palette_client)oracle.c" -o vpl-checked.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" $(palette_tape) -c "$<" -o vpl-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vpl-stock.o vpl-checked.o vpl-client.o $(FF_EXTRALIBS))
