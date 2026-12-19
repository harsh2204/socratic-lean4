// shadcn/ui Dialog (Radix), using the course theme.
import type { ComponentProps } from 'react'
import * as Primitive from '@radix-ui/react-dialog'

export const Dialog = Primitive.Root
export const DialogTrigger = Primitive.Trigger
export const DialogTitle = Primitive.Title
export const DialogDescription = Primitive.Description

export function DialogContent({ children, ...props }: ComponentProps<typeof Primitive.Content>) {
  return (
    <Primitive.Portal>
      <Primitive.Overlay data-slot="dialog-overlay" />
      <Primitive.Content data-slot="dialog-content" {...props}>
        {children}
        <Primitive.Close data-slot="dialog-close" aria-label="Close decoder">×</Primitive.Close>
      </Primitive.Content>
    </Primitive.Portal>
  )
}
