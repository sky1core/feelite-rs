import LexerCalls
import Identifier
import IdentifierPrefix
import IdentifierStart

namespace Feelite.Identifier

open Aeneas Aeneas.Std
noncomputable section

def product : IdentifierCall.Operations where
  code := LexerExtract.U32.Insts.CoreConvertFromChar.from
  width := LexerExtract.core.char.methods.Char.len_utf8
  ascii := LexerExtract.core.num.U8.is_ascii
  alpha := LexerExtract.core.num.U8.is_ascii_alphabetic
  digit := WidthExtract.core.num.U8.is_ascii_digit
  length := LexerExtract.core.str.Str.len
  empty := LexerExtract.core.str.Str.is_empty
  asBytes := LexerExtract.core.str.Str.as_bytes
  asciiText := LexerExtract.core.str.Str.is_ascii
  xidStart := LexerExtract.unicode_ident.is_xid_start
  xidContinue := LexerExtract.unicode_ident.is_xid_continue
  nfc := LexerExtract.unicode_normalization.quick_check.is_nfc
  suffix := LexerExtract.Str.Insts.CoreOpsIndexIndex.index
  index := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
  index_mut := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
  get := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
  get_mut := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
  get_unchecked := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
  get_unchecked_mut := LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
  next := core.str.iter.IteratorChars.next

theorem calls :
    LexerExtract.«syntax».names.name_prefix_len = IdentifierCall.«syntax».names.name_prefix_len product ∧
    LexerExtract.«syntax».names.nfc = IdentifierCall.«syntax».names.nfc product ∧
    LexerExtract.«syntax».names.identifier = IdentifierCall.«syntax».names.identifier product :=
  ⟨rfl, rfl, rfl⟩

end
end Feelite.Identifier
