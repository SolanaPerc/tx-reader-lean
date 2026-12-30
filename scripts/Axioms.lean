import TxReader

/-!
For scripts/check.sh: every claim of TxReader/Statements.lean has its proof, and which axioms the proof uses.
-/

example : TxReader.ReadsBack := TxReader.readsBack
#print axioms TxReader.readsBack
example : TxReader.ReadsExactly := TxReader.readsExactly
#print axioms TxReader.readsExactly
example : TxReader.OneByteString := TxReader.oneByteString
#print axioms TxReader.oneByteString
example : TxReader.TransactionReadsBack := TxReader.transactionReadsBack
#print axioms TxReader.transactionReadsBack
example : TxReader.TransactionReadsExactly := TxReader.transactionReadsExactly
#print axioms TxReader.transactionReadsExactly
example : TxReader.SizeLimit := TxReader.sizeLimit
#print axioms TxReader.sizeLimit
example : TxReader.IndexesExist := TxReader.indexesExist
#print axioms TxReader.indexesExist
example : TxReader.RolesListed := TxReader.rolesListed
#print axioms TxReader.rolesListed
example : TxReader.RolesTables := TxReader.rolesTables
#print axioms TxReader.rolesTables
example : TxReader.OneRole := TxReader.oneRole
#print axioms TxReader.oneRole
example : TxReader.PayerShown := TxReader.payerShown
#print axioms TxReader.payerShown
example : TxReader.NothingHidden := TxReader.nothingHidden
#print axioms TxReader.nothingHidden
example : TxReader.AmountAndReceiver := TxReader.amountAndReceiver
#print axioms TxReader.amountAndReceiver
example : TxReader.ActionsUnderstood := TxReader.actionsUnderstood
#print axioms TxReader.actionsUnderstood
example : TxReader.SummaryHonest := TxReader.summaryHonest
#print axioms TxReader.summaryHonest
example : TxReader.TextHonest := TxReader.textHonest
#print axioms TxReader.textHonest
example : TxReader.AddressesDiffer := TxReader.addressesDiffer
#print axioms TxReader.addressesDiffer
example : TxReader.ProgramsNamed := TxReader.programsNamed
#print axioms TxReader.programsNamed
example : TxReader.RealTransaction := TxReader.realTransaction
#print axioms TxReader.realTransaction
example : TxReader.SettingsFromBytes := TxReader.settingsFromBytes
#print axioms TxReader.settingsFromBytes
example : TxReader.UnknownSettingsRefused := TxReader.unknownSettingsRefused
#print axioms TxReader.unknownSettingsRefused
example : TxReader.WholeText := TxReader.wholeText
#print axioms TxReader.wholeText
example : TxReader.IgnoredMarked := TxReader.ignoredMarked
#print axioms TxReader.ignoredMarked
example : TxReader.RealTransactionV1 := TxReader.realTransactionV1
#print axioms TxReader.realTransactionV1
example : TxReader.SignersShown := TxReader.signersShown
#print axioms TxReader.signersShown
example : TxReader.FeeBound := TxReader.feeBound
#print axioms TxReader.feeBound
example : TxReader.OneReading := TxReader.oneReading
#print axioms TxReader.oneReading
