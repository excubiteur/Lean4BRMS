import SalesStudy.Rules
import Lean4BRMS.Text

namespace SalesStudy
open Lean4BRMS

/-- Invented figures: apples counted singly, rice in grams. A raw number enters
here in the unit its field declares. -/
def Example : Sales.Data where
  Countries := [⟨"SG"⟩, ⟨"MY"⟩, ⟨"AU"⟩]
  Products := [⟨"APPLE"⟩, ⟨"RICE"⟩]
  ListPrice k s := ⟨match k.Name, s.Name with
    | "SG", "APPLE" => 8/10 | "SG", _ => 45/10000
    | "MY", "APPLE" => 25/10 | "MY", _ => 12/1000
    | _, "APPLE" => 7/10 | _, _ => 5/1000⟩
  Ordered _ s := ⟨if s.Name == "APPLE" then 10 else 1000⟩
  ExchangeRate k := ⟨if k.Name == "SG" then 1 else if k.Name == "MY" then 3/10 else 9/10⟩

#guard Sales.Requirements Example
#guard (Sales.InvoiceTotal Example ⟨"SG"⟩).Value = 25/2
#guard (Sales.Revenue Example).Value = 344/10

-- one product's price on another's quantity
#check_failure fun (s t : Sales.Products) =>
  (canon% (Example.ListPrice ⟨"SG"⟩ s * Example.Ordered ⟨"SG"⟩ t) :
    Quantity (Dimension.Member "cur" "SG"))
-- a product where a country belongs
#check_failure fun (s : Sales.Products) => Example.ExchangeRate s
-- adding two countries' invoices without an exchange rate
#check_failure Sales.InvoiceTotal Example ⟨"SG"⟩ + Sales.InvoiceTotal Example ⟨"MY"⟩

end SalesStudy
